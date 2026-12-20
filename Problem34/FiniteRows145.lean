import Problem34.FiniteCertificate

namespace Problem34

set_option exponentiation.threshold 2500 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The kernel checks all candidate factor counts at gaps 81 through 145. -/
theorem finiteRowsCheck_81_145 : finiteRowsCheck 81 145 = true := by decide +kernel

end Problem34

#print axioms Problem34.finiteRowsCheck_81_145
