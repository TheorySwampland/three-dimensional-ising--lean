import IsingI.Negative
open ConstructiveQFT.Model.Ising3D.ScalingLimit
example {ν : CriticalState} {p : NormalizationProbe} {N : ℕ → ℕ} {μ : FieldLaw}
    (h : PositiveFourthLimit ν p N μ) :
    QFTModel.Ising3D.QuantumFieldTheory.HasNegativeFourthCumulants μ :=
  IsingI.negative_of_positive_fourth h
#print axioms IsingI.negative_of_positive_fourth
#print axioms IsingI.fourthDeficit_pos
run_cmd do
  let modules := (← Lean.getEnv).header.moduleNames
  for name in modules do
    if name.toString.contains "Challenge" then
      throwError "Challenge module found in proof dependency {name}"
