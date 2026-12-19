module

public import StressTensor.IsingIII.StarCore.Prefix

/-! Magnetic polynomial operators on the actual common invariant domain.
The same list determines the operator and its formal adjoint. Convergence
is asserted at the vacuum alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open StressTensor.IsingIII.RealTime.Schur
open scoped Topology ComplexConjugate InnerProductSpace
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {Label : Type*} {R : WightmanFamily 2} {O : Set (Point 2)}
    {J : JointField 2 (GNS.space R) Label}
    {w : List (JointField.Letter 2 Label)}
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {σ : Label} {v : List RealTest}

/-- A magnetic polynomial acting on an arbitrary vector in the joint domain. -/
def magneticOp (J : JointField 2 (GNS.space R) Label) (σ : Label)
    (P : List (ℂ × List RealTest)) : Module.End ℂ J.domain :=
  (P.map fun a => a.1 • J.word (magneticWord σ a.2)).sum

/-- The formal adjoint on the given domain. -/
def magneticOpStar (J : JointField 2 (GNS.space R) Label) (σ : Label)
    (P : List (ℂ × List RealTest)) : Module.End ℂ J.domain :=
  (P.map fun a => conj a.1 • J.word (magneticWord σ a.2.reverse)).sum

theorem magneticOp_vacuum (hm : Magnetic J σ) (P : List (ℂ × List RealTest)) :
    (magneticOp J σ P J.vacuum).val = eval R P := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    change a.1 • J.vector (magneticWord σ a.2) + (magneticOp J σ P J.vacuum).val =
      a.1 • GNS.vector R a.2 + eval R P
    rw [hm.2, ih]

theorem magneticOpStar_vacuum (hm : Magnetic J σ) (P : List (ℂ × List RealTest)) :
    (magneticOpStar J σ P J.vacuum).val = evalStar R P := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    change conj a.1 • J.vector (magneticWord σ a.2.reverse) +
      (magneticOpStar J σ P J.vacuum).val = conj a.1 • GNS.vector R a.2.reverse + evalStar R P
    rw [hm.2, ih]

private theorem magnetic_word_adjoint (hJ : J.IsRegular) (hm : Magnetic J σ)
    (v : List RealTest) (ξ η : J.domain) :
    ⟪(J.word (magneticWord σ v) ξ).val, η.val⟫_ℂ =
      ⟪ξ.val, (J.word (magneticWord σ v.reverse) η).val⟫_ℂ := by
  induction v generalizing η with
  | nil => rfl
  | cons f v ih =>
    have hs := hJ.adjoint σ (JointField.complexify f)
      (J.word (magneticWord σ v) ξ) η
    rw [hm.1, magnetic_real, ih] at hs
    simpa only [JointField.word, magneticWord, magneticLetter, List.map_cons, List.prod_cons,
      List.reverse_cons, List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one,
      mul_apply_eq_comp] using hs

/-- Adjointness is the exact common-domain identity used in a word. -/
theorem magneticOp_adjoint (hJ : J.IsRegular) (hm : Magnetic J σ)
    (P : List (ℂ × List RealTest)) (ξ η : J.domain) :
    ⟪(magneticOp J σ P ξ).val, η.val⟫_ℂ =
      ⟪ξ.val, (magneticOpStar J σ P η).val⟫_ℂ := by
  induction P with
  | nil => simp [magneticOp, magneticOpStar]
  | cons a P ih =>
    change ⟪a.1 • (J.word (magneticWord σ a.2) ξ).val + (magneticOp J σ P ξ).val, η.val⟫_ℂ =
      ⟪ξ.val, conj a.1 • (J.word (magneticWord σ a.2.reverse) η).val +
        (magneticOpStar J σ P η).val⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      magnetic_word_adjoint hJ hm, ih]

/-- One sequence of genuine operators and their common-domain adjoints. -/
theorem HasPairCore.operator_sequence (ho : HasPairCore R O) (hm : Magnetic J σ)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R O) a) :
    ∃ P : ℕ → List (ℂ × List RealTest),
      (∀ n, ∀ a ∈ P n, FieldIdentity.LocalWord O a.2) ∧
      Tendsto (fun n => (magneticOp J σ (P n) J.vacuum).val) atTop (𝓝 (J.vector w)) ∧
      Tendsto (fun n => (magneticOpStar J σ (P n) J.vacuum).val) atTop
        (𝓝 (J.vector (J.starWord w))) := by
  obtain ⟨P,hP,hx,hy⟩ := sequence_of_mem (ho.joint_word hm.vacuum ha)
  exact ⟨P,hP,hx.congr (fun n => (magneticOp_vacuum hm (P n)).symm),
    hy.congr (fun n => (magneticOpStar_vacuum hm (P n)).symm)⟩

end StressTensor.IsingIII.StarCore
end
