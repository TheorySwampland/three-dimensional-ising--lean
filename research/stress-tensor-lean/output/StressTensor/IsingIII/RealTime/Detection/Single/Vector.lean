module

public import StressTensor.IsingIII.RealTime.Detection.Single.Product
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Chain

/-! A magnetic point word is the prescribed ordered narrowing limit in
the original GNS space. Its pairing with the stress vacuum column recovers
the given mixed kernel at the reflected physical centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Detection.Single

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place foot)
open StressTensor.IsingIII.RealTime.Chain
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector vector_eq_chain)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    {n : ℕ}

theorem centers_involutive (d : ℝ) (X : Config 2 n) : centers d (centers d X) = X := by
  funext i j
  cases j using Fin.cases with
  | zero => rw [centers_time, centers_time, sub_sub_cancel]
  | succ j => exact congrFun ((centers_foot d (centers d X) i).trans (centers_foot d X i)) j

theorem reflected_involutive (X : Config 2 n) : reflected (reflected X) = X := by
  rw [← centers_unit, ← centers_unit, centers_involutive]

theorem bare_vector (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (q : Point 2) (A : Tensor)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Y : Config 2 n) (hY : StrictMono fun k => -(Y k 0)) (hp : ∀ k, Y k 0 < q 0 - s) :
    ⟪vector h (centers (q 0 - s) Y), D.bare M (foot q) A hs ht (GNS.vacuum R)⟫_ℂ =
      (T.kernel 1 n ![q] Y ![A] : ℂ) := by
  have ho : StrictMono fun k => centers (q 0 - s) Y k 0 := by
    intro k l hkl
    simp only [centers_time]
    have he : -(Y k 0) < -(Y l 0) := hY hkl
    linarith only [he]
  have hh (k : Fin n) : 0 < centers (q 0 - s) Y k 0 := by
    rw [centers_time]
    exact sub_pos.mpr (hp k)
  obtain ⟨b,hb,h₀⟩ := exists_zero_cut (centers (q 0 - s) Y) ho hh
  rw [vector_eq_chain h ha M _ b hb h₀]
  exact bare_product D M hℓ hT q A hs ht Y b hb h₀

theorem bare_ordered (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (q : Point 2) (A : Tensor)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X : Config 2 n) (hX : Ordered X) :
    ⟪vector h X, D.bare M (foot q) A hs ht (GNS.vacuum R)⟫_ℂ =
      (T.kernel 1 n ![q] (centers (q 0 - s) X) ![A] : ℂ) := by
  have hm : StrictMono fun k => -(centers (q 0 - s) X k 0) := by
    intro i j hij
    simp only [centers_time]
    have he : X i 0 < X j 0 := hX.2 hij
    linarith only [he]
  have hp (k : Fin n) : centers (q 0 - s) X k 0 < q 0 - s := by
    rw [centers_time]
    exact sub_lt_self _ (hX.1 k)
  have he := bare_vector D M hℓ hT q A hs ht (centers (q 0 - s) X) hm hp
  rwa [centers_involutive] at he

theorem gap_ordered (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (q : Point 2) (i j : Fin 3)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X : Config 2 n) (hX : Ordered X) :
    ⟪vector h X, D.gap M (foot q) i j hs ht (GNS.vacuum R)⟫_ℂ =
      phase i j * (T.kernel 1 n ![q] (centers (q 0 - s) X) ![Matrix.single i j 1] : ℂ) := by
  rw [D.gap_inner]
  exact congrArg (phase i j * ·) (bare_ordered D M hℓ hT q (component i j) hs ht X hX)

/-- Every ordered point vector tests the same unit-damped stress. -/
theorem bT_ordered (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (X : Config 2 n) (hX : Ordered X) (i j : Fin 3) :
    ⟪vector h X, bT D M i j⟫_ℂ =
      phase i j * (T.kernel 1 n ![0] (reflected X) ![Matrix.single i j 1] : ℂ) := by
  have he := gap_ordered D M hℓ hT 0 i j one_pos one_pos X hX
  rw [Pi.zero_apply, zero_sub, centers_unit] at he
  exact he

theorem bT_vector_near (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (Y : Config 2 n) (hY : StrictMono fun k => -(Y k 0)) (hp : ∀ k, 1 < -(Y k 0))
    (i j : Fin 3) :
    ⟪vector h (reflected Y), bT D M i j⟫_ℂ =
      phase i j * (T.kernel 1 n ![0] Y ![Matrix.single i j 1] : ℂ) := by
  obtain ⟨b,hb,h₀⟩ := reflected_cuts Y hY hp
  rw [vector_eq_chain h ha M _ b hb h₀]
  exact bT_product D M hℓ hT Y b hb h₀ i j

/-- One unit of clearance after subtracting the damping at the
origin. No separate choice of point vectors or normalization occurs. -/
theorem bT_vector (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (n : ℕ)
    (Y : Config 2 n) (hY : StrictMono fun k => -(Y k 0)) (hp : ∀ k, 2 < -(Y k 0))
    (i j : Fin 3) :
    ⟪vector h (fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0), bT D M i j⟫_ℂ =
      phase i j * (T.kernel 1 n ![0] Y ![Matrix.single i j 1] : ℂ) :=
  bT_vector_near D M hℓ hT Y hY (fun k => one_lt_two.trans (hp k)) i j

set_option pp.proofs true

#check @centers_involutive
#print axioms centers_involutive
#check @reflected_involutive
#print axioms reflected_involutive
#check @bare_vector
#print axioms bare_vector
#check @bare_ordered
#print axioms bare_ordered
#check @gap_ordered
#print axioms gap_ordered
#check @bT_ordered
#print axioms bT_ordered
#check @bT_vector_near
#print axioms bT_vector_near
#check @bT_vector
#print axioms bT_vector

end StressTensor.IsingIII.RealTime.Detection.Single
end
