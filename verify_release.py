"""Verify the three v1.1.0 results with Python 3.10+, Git and Lake."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STANDALONE = {"ExactOrder": ("AllBasesWaring.exactOrder", 29),
              "Three": ("BinarySquares.mfcs_conjecture_13", 6)}


def run(*args, stdin=""):
    result = subprocess.run(args, cwd=ROOT, input=stdin, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout or f"Command failed: {args}")
    return result.stdout


def sources():
    result = {}
    for line in (ROOT / "checks/lean-1.1.sha256").read_text().splitlines():
        digest, filename = line.split("  ")
        path = Path(filename)
        data = (ROOT / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Hash mismatch: {filename}")
        text = data.decode("utf-8-sig")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", text):
            raise ValueError(f"Check assumptions in {filename}")
        result[path] = text
    expected = {Path("Proofs", f"{name}.lean") for name in STANDALONE}
    expected.update(p.relative_to(ROOT) for p in (ROOT / "Problem34").glob("*.lean"))
    if result.keys() != expected or len(result) != 102:
        raise ValueError("Unexpected source selection")
    return result


def audit(log, names):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log)
    if len(reports) != log.count("depends on axioms:"):
        raise ValueError("Unrecognised axiom report")
    found = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
    for name, listing in reports:
        if set(listing.replace(",", " ").split()) - ALLOWED:
            raise ValueError(f"Unexpected axioms for {name}: {listing}")
        found.add(name)
    if names != found:
        raise ValueError(f"Check axiom reports: {names ^ found}")


def verify(jobs, tmp):
    version = run("lean", "--version").strip()
    print(version, flush=True)
    if "version 4.33.1," not in version or LEAN not in version:
        raise ValueError("Unexpected Lean toolchain")
    if run("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD").strip() != MATHLIB:
        raise ValueError("Unexpected Mathlib revision")
    files = sources()
    (tmp / "Problem34").mkdir()
    os.environ["LEAN_PATH"] = str(tmp) + os.pathsep + os.environ["LEAN_PATH"]
    lean = ["lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true"]
    graph = TopologicalSorter()
    names = {"PowerDiagonal.diagonal_sparse_deletions"}
    for path, text in files.items():
        if path.parent.name == "Problem34" and path.stem != "Diagonal":
            decls = re.findall(r"^(?:@\[.*?\]\s+)?(?:theorem|lemma)\s+([\w.]+)", text, re.M)
            names.update("Problem34." + name for name in decls)
            names.update(re.findall(r"^#print axioms ([\w.]+)", text, re.M))
        deps = re.findall(r"^import Problem34\.(\w+)", text, re.M)
        graph.add(path, *(Path("Problem34", dep + ".lean") for dep in deps))
    if len(names) != 268:
        raise ValueError("Unexpected Problem 34 audit selection")

    def compile_one(path):
        if path.parent.name == "Proofs":
            theorem, count = STANDALONE[path.stem]
            printed = set(re.findall(r"^#print axioms ([\w.]+)", files[path], re.M))
            if theorem not in printed or len(printed) != count:
                raise ValueError(f"Check audit list for {path}")
            audit(run(*lean, "-DrelaxedAutoImplicit=false", path), printed)
            print(f"PASS {theorem}, {count} axiom reports", flush=True)
        else:
            run(*lean, "-R", ROOT, "-o", tmp / path.with_suffix(".olean"), ROOT / path)
            print(f"Built {path}", flush=True)

    graph.prepare()
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            for path in graph.get_ready():
                pending[pool.submit(compile_one, path)] = path
            for task in wait(pending, return_when=FIRST_COMPLETED).done:
                task.result()
                graph.done(pending.pop(task))
    checks = ["import Problem34.Complete"] + ["#print axioms " + n for n in sorted(names)]
    audit(run(*lean, "--stdin", stdin="\n".join(checks) + "\n"), names)
    print("PASS Problem34.Complete, 100 modules, 268 axiom reports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.inside_lake:
        with tempfile.TemporaryDirectory() as directory:
            verify(args.jobs, Path(directory))
    else:
        cmd = ["lake", "env", sys.executable, "-I", str(Path(__file__).resolve()),
               "--inside-lake", "--jobs", str(args.jobs)]
        sys.exit(subprocess.call(cmd, cwd=ROOT, env=dict(os.environ, LEAN_PATH="")))
