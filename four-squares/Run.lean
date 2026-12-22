import Fast

/-!
# Evaluate the two estimates at one or more nonnegative targets

OpenAI Codex agents wrote this calculator for the BarisLabs research directed by Baris Ari.

Print fractions so that the estimate is reproducible without floating-point arithmetic.
The finite bounds apply to these fractions before any rounding.
-/

open BinarySquares BinarySquares.Line

private def reportEstimate (n : ℕ) (sorted : Bool) : IO Unit := do
  let label := if sorted then "unordered" else "ordered"
  let q := fastEstimate sorted n
  let m := cutoff n
  let bound := (if sorted then 20 else 480) * m * 2 ^ m
  IO.println s!"  {label} estimate {q.num}/{q.den}    absolute error at most {bound}"

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Supply one or more nonnegative integers."
    return 1
  for arg in args do
    let some n := arg.toNat? | do
      IO.eprintln s!"Expected a nonnegative integer, got {arg}."
      return 1
    IO.println s!"N = {n}"
    reportEstimate n false
    reportEstimate n true
  return 0
