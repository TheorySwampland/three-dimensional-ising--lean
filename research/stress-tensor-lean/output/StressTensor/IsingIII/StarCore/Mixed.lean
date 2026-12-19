module

public import StressTensor.IsingIII.StarCore.Complex.Main
public import StressTensor.IsingIII.StarCore.Polynomial

/-! Original and adjoint field labels may be interspersed with magnetic
letters with arbitrary complex smearings. The prefix can be any finite
magnetic polynomial supported in the same region. -/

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

/-- Affiliation is required only for the additional field components.
Magnetic smearings are handled on the original magnetic graph. -/
theorem mixed_slots (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular)
    (hm : Magnetic J σ) (hw : JointField.IsLocalWord O w)
    (ha : ∀ a ∈ w, a.1 = σ ∨ J.AffiliatedOn a.1 O (Edge.localAlg R O) ∨
      J.AffiliatedOn (J.adjoint a.1) O (Edge.localAlg R O)) :
    ∀ a ∈ w, LocalSlot J (Edge.localAlg R O) a := by
  intro a ha'
  obtain ⟨hc,hs⟩ := hw a ha'
  rcases ha a ha' with he | h₁ | h₂
  · rw [← he] at hm
    exact complex_magnetic_slot h hJ hm hc hs
  · exact localSlot_of_affiliated hJ (h₁ a.2 hc hs)
  · exact localSlot_of_either hJ (.inr (h₂ _
      (by rw [HasCompactSupport, conjugate_tsupport]; exact hc)
      (by rw [conjugate_tsupport]; exact hs)))

theorem HasPairCore.mixed_operator_sequence (ho : HasPairCore R O)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular)
    (hm : Magnetic J σ) (hw : JointField.IsLocalWord O w)
    (ha : ∀ a ∈ w, a.1 = σ ∨ J.AffiliatedOn a.1 O (Edge.localAlg R O) ∨
      J.AffiliatedOn (J.adjoint a.1) O (Edge.localAlg R O)) :
    ∃ P : ℕ → List (ℂ × List RealTest),
      (∀ n, ∀ a ∈ P n, FieldIdentity.LocalWord O a.2) ∧
      Tendsto (fun n => (magneticOp J σ (P n) J.vacuum).val) atTop (𝓝 (J.vector w)) ∧
      Tendsto (fun n => (magneticOpStar J σ (P n) J.vacuum).val) atTop
        (𝓝 (J.vector (J.starWord w))) :=
  ho.operator_sequence hm (mixed_slots h hJ hm hw ha)

/-- The conjugate scaling on the second coordinate is essential. -/
theorem HasPairCore.smul_pair (ho : HasPairCore R O) {x y : GNS.space R}
    (hp : (x,y) ∈ (pairSpan R O).topologicalClosure) (c : ℂ) :
    (c • x, conj c • y) ∈ (pairSpan R O).topologicalClosure := by
  apply ho.iff_commutant.mpr
  intro B hB
  rw [inner_smul_right, inner_smul_left, starRingEnd_self_apply,
    pair_commutant_star hp B hB]

theorem HasPairCore.polynomial_prefix (ho : HasPairCore R O)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular) (hm : Magnetic J σ)
    {P : List (ℂ × List RealTest)} (hP : ∀ a ∈ P, FieldIdentity.LocalWord O a.2)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R O) a) :
    ((magneticOpStar J σ P (J.word w J.vacuum)).val,
      (J.word (J.starWord w) (magneticOp J σ P J.vacuum)).val) ∈
        (pairSpan R O).topologicalClosure := by
  induction P with
  | nil =>
    simp only [magneticOpStar, magneticOp, List.map_nil, List.sum_nil, LinearMap.zero_apply,
      Submodule.coe_zero, map_zero]
    exact (pairSpan R O).topologicalClosure.zero_mem
  | cons a P ih =>
    have hh := ho.smul_pair (ho.prefix_apply h hJ hm (hP a List.mem_cons_self) ha) (conj a.1)
    rw [starRingEnd_self_apply] at hh
    have ht := ih (fun b hb => hP b (List.mem_cons_of_mem a hb))
    change (conj a.1 • (J.word (magneticWord σ a.2.reverse) (J.word w J.vacuum)).val +
        (magneticOpStar J σ P (J.word w J.vacuum)).val,
      (J.word (J.starWord w) (a.1 • J.word (magneticWord σ a.2) J.vacuum +
        magneticOp J σ P J.vacuum)).val) ∈ _
    rw [map_add, map_smul]
    exact (pairSpan R O).topologicalClosure.add_mem hh ht

end StressTensor.IsingIII.StarCore
end
