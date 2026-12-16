import IsingI.AllScales
open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter IsingI
variable {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
example (hb : UniformBubble ν) (hp : ∀ j, 0 < N j)
    (hN : StrictMono N) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ) :
    QFTModel.Ising3D.QuantumFieldTheory.HasNegativeFourthCumulants μ ∧
      QFTModel.Ising3D.QuantumFieldTheory.HasNonGaussianMarginal μ :=
  negative_of_selection hb hp hN ht hm
#print axioms IsingI.UniformBubble.tail
#print axioms IsingI.positiveFourth_of_bubbleScales
#print axioms IsingI.positiveFourth_of_selection
#print axioms IsingI.negative_of_selection
run_cmd do
  for name in (← Lean.getEnv).header.moduleNames do
    if name.toString.contains "Challenge" then
      throwError "Challenge module found in proof dependency {name}"
