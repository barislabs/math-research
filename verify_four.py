"""Replay the four-binary-square proofs and check the Lean calculator."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FAST = "Proofs/Fast.lean"
RUN = "four-squares/Run.lean"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN = ["lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
        "-DwarningAsError=true"]

EXAMPLES = ("0", "30", "3069", "3148800")
EXPECTED = """\
N = 0
  ordered estimate 1/1    absolute error at most 0
  unordered estimate 1/1    absolute error at most 0
N = 30
  ordered estimate 4/1    absolute error at most 3840
  unordered estimate 1/1    absolute error at most 160
N = 3069
  ordered estimate 13750377/4340    absolute error at most 184320
  unordered estimate 5781299/34720    absolute error at most 7680
N = 3148800
  ordered estimate 92627685958562143/1026021570    absolute error at most 10813440
  unordered estimate 93437558642474953/24624517680    absolute error at most 450560
"""


def run(args, *, cwd, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout.strip() or f"Command failed: {args}")
    return result.stdout


def check_pins(project):
    version = run(["lean", "--version"], cwd=project).strip()
    if "version 4.33.1," not in version or f"commit {LEAN_COMMIT}," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    mathlib = project / ".lake/packages/mathlib"
    revision = run(["git", "rev-parse", "HEAD"], cwd=mathlib).strip()
    if revision != MATHLIB_COMMIT:
        raise ValueError(f"Unexpected Mathlib revision: {revision}")
    search = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    expected = (mathlib / ".lake/build/lib/lean").resolve()
    if expected not in {Path(entry).resolve() for entry in search if entry}:
        raise ValueError("Lake did not select the pinned Mathlib package")
    print(version, flush=True)
    print(f"Mathlib {revision}", flush=True)


def check_sources():
    sources = {}
    manifest = ROOT / "checks/lean-1.2.sha256"
    for line in manifest.read_text(encoding="ascii").splitlines():
        digest, filename = line.split("  ")
        if filename not in {FAST, RUN} or filename in sources:
            raise ValueError(f"Unexpected source entry: {filename}")
        source = (ROOT / filename).read_bytes()
        if hashlib.sha256(source).hexdigest() != digest:
            raise ValueError(f"Hash mismatch: {filename}")
        sources[filename] = source
    if sources.keys() != {FAST, RUN}:
        raise ValueError("Missing four-square release source")
    return sources


def theorem_names(source):
    """Read the top-level declarations in the checksum-verified Lean source."""
    scopes, public, private = [], set(), set()
    for line in source.splitlines():
        if line.startswith("namespace "):
            scopes.append(line.split()[1])
        elif line == "section":
            scopes.append(None)
        elif line == "end" or line.startswith("end "):
            scopes.pop()
        else:
            match = re.match(r"(private )?(?:theorem|lemma) (\w+)", line)
            if match:
                name = ".".join([*(scope for scope in scopes if scope), match[2]])
                (private if match[1] else public).add(name)
    if scopes:
        raise ValueError("Unclosed Lean namespace or section")
    return public, private


def audit(log, public, private):
    pattern = re.compile(r"'([^']+)' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^]]*)\])")
    reports = list(pattern.finditer(log))
    if len(reports) != len(public) + len(private):
        raise ValueError(f"Wrong number of axiom reports:\n{log}")
    seen_public, seen_private = set(), set()
    for report in reports:
        name, listing = report.groups()
        hidden = re.fullmatch(r"_private\.Fast\.\d+\.(.+)", name)
        if hidden:
            seen_private.add(hidden[1])
        else:
            seen_public.add(name)
        if set((listing or "").replace(",", " ").split()) - ALLOWED:
            raise ValueError(f"Unexpected axioms for {name}: {listing}")
    if seen_public != public or seen_private != private:
        diff = (seen_public ^ public) | (seen_private ^ private)
        raise ValueError(f"Missing or unexpected axiom reports: {sorted(diff)}")


def verify(project, targets):
    sources = check_sources()
    check_pins(project)
    fast = sources[FAST].decode("utf-8")
    public, private = theorem_names(fast)
    printed = re.findall(r"^#print axioms ([\w.]+)$", fast, re.M)
    if (len(public), len(private), len(printed)) != (90, 162, 90) or set(printed) != public:
        raise ValueError("Unexpected theorem or audit selection")
    if theorem_names(sources[RUN].decode("utf-8")) != (set(), set()):
        raise ValueError("Unexpected theorem declaration in calculator")

    with tempfile.TemporaryDirectory(prefix="four-binary-squares-") as directory:
        temp = Path(directory)
        checks = "".join(f"#print axioms {name}\n" for name in sorted(private))
        copied_fast = temp / "Fast.lean"
        copied_fast.write_bytes(sources[FAST] + b"\n" + checks.encode("utf-8"))
        copied_run = temp / "Run.lean"
        copied_run.write_bytes(sources[RUN])
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, os.environ["LEAN_PATH"]]))
        log = run([*LEAN, "-o", "Fast.olean", copied_fast.name], cwd=temp, env=env)
        audit(log, public, private)
        print(f"PASS {len(public)} public and {len(private)} private theorem audits", flush=True)

        command = [*LEAN, "--run", copied_run.name]
        sample = run([*command, *EXAMPLES], cwd=temp, env=env)
        if sample != EXPECTED:
            raise ValueError(f"Unexpected calculator output:\n{sample}")
        print(f"PASS calculator at {', '.join(EXAMPLES)}", flush=True)
        if targets:
            print(run([*command, *targets], cwd=temp, env=env), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", metavar="N",
                        help="also print estimates for these nonnegative integers")
    parser.add_argument("--lake-project", type=Path, default=ROOT,
                        help="reuse another Lake project's pinned dependencies")
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if any(not value.isascii() or not value.isdecimal() for value in args.targets):
        parser.error("calculator targets must be nonnegative decimal integers")
    project = args.lake_project.resolve()
    try:
        if args.inside_lake:
            verify(project, args.targets)
        else:
            command = ["lake", "env", sys.executable, "-I", str(Path(__file__).resolve()),
                       "--inside-lake", "--lake-project", str(project), *args.targets]
            env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
            sys.exit(subprocess.call(command, cwd=project, env=env))
    except (OSError, RuntimeError, ValueError) as error:
        sys.exit(f"Verification failed: {error}")
