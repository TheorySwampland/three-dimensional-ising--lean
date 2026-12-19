module

public import StressTensor.IsingIII.RealTime.Chain.Mixed
public import StressTensor.IsingIII.RealTime.Chain.Magnetic

/-! All letters at time zero. Only the two adjacent positive gaps occur in
each factor. In particular no choice of a microscopic radius survives in
the ordered vacuum product. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (M : Unit.Model μ R p) (D : Source h p ha) {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    {k m n : ℕ}

def letter (A : Fin k → Tensor) (j : Fin k ⊕ Fin m) (q : Point 2)
    {l r : ℝ} (hl : l < q 0) (hr : q 0 < r) : GNS.space R →L[ℂ] GNS.space R :=
  match j with
  | .inl i => D.bare M (foot q) (A i) (sub_pos.mpr hl) (sub_pos.mpr hr)
  | .inr _ => magnetic h ha M (foot q) (sub_pos.mpr hl) (sub_pos.mpr hr)

def euclidean (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ) (hb : Between (Sum.elim x y) e b) :
    GNS.space R →L[ℂ] GNS.space R :=
  (List.ofFn fun i => letter M D A (e i) (Sum.elim x y (e i)) (hb i).1 (hb i).2).prod

theorem letter_eq (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (j : Fin k ⊕ Fin m) {l u : ℝ} (hl : l < Sum.elim x y j 0) (hu : Sum.elim x y j 0 < u)
    (r : Fin k ⊕ Fin m → ℝ) (hr : ∀ j, 0 < r j)
    (hρ : r j ≤ min (Sum.elim x y j 0 - l) (u - Sum.elim x y j 0)) :
    letter M D A j (Sum.elim x y j) hl hu =
      segment M (tangent h p ha) (slot_cap D x y A r hr j) l u := by
  cases j with
  | inl i => exact D.bare_at M (x i) (A i) hl hu (hr _) hρ
  | inr i => exact magnetic_at h ha M (y i) hl hu (hr _) hρ

theorem euclidean_eq (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ)
    (r : Fin k ⊕ Fin m → ℝ) (hr : Fits (Sum.elim x y) e b r) :
    euclidean M D x y A e b hr.between = mixed M D x y A e b r hr.pos := by
  unfold euclidean mixed word
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact letter_eq M D x y A (e i) (hr.between i).1 (hr.between i).2 r hr.pos
    (le_min (hr.left i).le (hr.right i).le)

theorem euclidean_kernel (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ)
    (hb : Between (Sum.elim x y) e b) :
    ⟪GNS.vacuum R, euclidean M D x y A e b hb (GNS.vacuum R)⟫_ℂ =
      (T.kernel k m x y A : ℂ) := by
  obtain ⟨r, hr⟩ := hb.radii
  rw [euclidean_eq M D x y A e b r hr, ordered_kernel M D hℓ hT x y A e b r hr]

end StressTensor.IsingIII.RealTime.Chain
end
