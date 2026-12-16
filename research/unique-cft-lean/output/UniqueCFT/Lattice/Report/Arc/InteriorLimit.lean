module

public import UniqueCFT.Lattice.Report.Arc.MarkedPower
public import UniqueCFT.Analysis.Rigidity.Ward.LegLimit

/-! The normalized contribution of an actual interior insertion
is the one-leg response at the relative cutoff radius. This
holds for arbitrary cofinal powers, with shifted cutoff indices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Differential

open Rigidity.Arc Rigidity.Ward QFTModel.Ising3D Filter Real
open scoped TensorProduct Topology

variable {A B H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

set_option maxHeartbeats 1000000 in
theorem interior_decay (D : Differential A B)
    (C : Module.End A (Mark A H)) (T : Module.End ℝ (Mark A H))
    (hT : ∀ x, C (T x) = x) (L : Local B Y →ₗ[B] Mark B H)
    (M : Mark A H →ₗ[A] Local A Y) (hm : ∀ x, L (D.lowerMap M x) = x)
    (V : Local B Y) (χ : ℕ → Site →₀ ℝ) (b τ : ℝ)
    {s : ℕ → ℝ} {n : ℕ → ℕ} {α c U W : ℝ}
    (hn : Tendsto n atTop atTop) (ha : 0 < α) (hs : ∀ᶠ k in atTop, n k * α ≤ s k)
    (hc : 0 < c) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    let _ := inducedGroup (Mark A H)
    let _ := inducedSpace (Mark A H)
    let _ := inducedComplete (Mark A H)
    let _ := inducedGroup (Mark B H)
    let _ := inducedSpace (Mark B H)
    let _ := inducedComplete (Mark B H)
    let p := D.projectTensor H
    let δ := D.dotTensor H
    ∀ (X : Mark A H →L[ℝ] Mark A H) (Z Γ S : Mark B H →L[ℝ] Mark B H)
      (J : ℝ → Mark B H →L[ℝ] Mark B H),
      flow X τ = markedStep b C → flow Z τ = markedStep b (D.lowerMap C) →
      IsNilpotent Z → Flux Z J S → (∀ x, p (X x) = Z (p x)) →
      (∀ t x, twist X Z (δ + Γ.comp p) t x = (δ + Γ.comp p) x + J t (p x)) →
      (∀ᶠ k in atTop, ‖markOperator (connection D L M V (χ k)) - J (s k) - Γ‖ ≤
        U/(exp (s k))^c + W*(exp (s k))^(-1/2:ℝ)) →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, ∀ x : Mark A H,
        ‖(D.lowerMap C ^ n k) (L (Far.interior D M ((T^(n k)) x) V (χ k))) -
          ((δ + Γ.comp p) x + J (s k-n k*τ) (p x))‖ ≤ K*r^(n k)*‖p x‖ := by
  let _ := inducedGroup (Mark A H)
  let _ := inducedSpace (Mark A H)
  let _ := inducedComplete (Mark A H)
  let _ := inducedGroup (Mark B H)
  let _ := inducedSpace (Mark B H)
  let _ := inducedComplete (Mark B H)
  let P := fun k => markOperator (connection D L M V (χ k))
  dsimp only
  intro X Z Γ S J hX hZ hz hj hp hQ hP
  obtain ⟨r,hr,hr',K,hK,hh⟩ := calibrated_twist_decay (P := P)
    (δ := D.dotTensor H) (p := D.projectTensor H) (Γ := Γ)
    hp hj hQ hz τ hn ha hs hc hU hW hP
  refine ⟨r,hr,hr',K,hK,?_⟩
  filter_upwards [hh] with k hk x
  rw [D.interior_flow C T hT L M hm V _ b τ _ X Z hX hZ]
  exact hk x

end UniqueCFT.Report.Arc.Differential
end
