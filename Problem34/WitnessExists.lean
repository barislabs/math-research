import Problem34.FiniteCases
import Problem34.WitnessReduction

/-! The least positive gap has a witness by the finite or tail estimate.
Extending that witness proves the entropy conditions at every larger gap. -/

namespace Problem34

/-- Above the threshold, the patterns have a symmetric probability law with
both of the strict entropy bounds for the fixed-block construction. -/
theorem exists_symmetric_entropy_witness {k q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q)
    (hgt : 2 < threshold k q) : ∃ P : WitnessPattern k q → ℝ, IsEntropyWitness P := by
  exact exists_symmetric_entropy_witness_of_checks
    (fun _ _ hq' hk' => finiteGapCheck_all hq' hk') hk hq hgt

end Problem34

#print axioms Problem34.exists_symmetric_entropy_witness
