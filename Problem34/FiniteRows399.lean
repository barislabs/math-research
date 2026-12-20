import Problem34.FiniteCertificate

namespace Problem34

set_option exponentiation.threshold 2500 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The kernel checks all candidate factor counts at gaps 338 through 399. -/
theorem finiteRowsCheck_338_399 : finiteRowsCheck 338 399 = true := by decide +kernel

end Problem34

#print axioms Problem34.finiteRowsCheck_338_399
