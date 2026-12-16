module

public import UniqueCFT.Lattice.SignedPivot.OrdinarySector
public import UniqueCFT.Lattice.SignedPivot.Row
public import UniqueCFT.Lattice.Fusion.Reading
import UniqueCFT.Lattice.Fusion.Leg.Density

/-! The finite-box two-probe estimate with the reference sources
and their supports discharged uniformly. Only the factors in the
augmented domain remain as input at each sufficiently large box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (NormalizationTest RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit hiding RealTest
open IsingI.BoxHit (density density_pos)

variable {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ} {f g : RealTest}


open Filter Mixing

theorem LegBounds.applied {η : ℝ} (l : LegBounds ν n m D N C η) (p : NormalizationTest)
    (hf : WindowTest 2 3 f) (hg : WindowTest (1/2) 1 g)
    (hc : 1 ≤ C) (he : 0 < η) (he' : η ≤ 1) {K δ ε : ℝ}
    (hk : 4*C ≤ K) (hk' : C^2 ≤ K) (hd : 4*η ≤ δ) (hr : ReadingAccurate N K δ ε)
    (hs : ∀ L, ∑ x, boxDose ν p n f L x ≤ C / Real.sqrt (density ν n))
    (ht : ∀ L, ∑ y, boxDose ν p m g L y ≤ C / Real.sqrt (density ν m)) :
    ∀ᶠ L : ℕ in atTop,
      let G := ghost (Grid.graph (box L)) (boxDose ν p n f L) (boxDose ν p m g L)
        (boxDose_nonneg ν p hf n L) (boxDose_nonneg ν p hg m L)
      let S := (fun i : Fin N => evenShell (shellRadius n D i))
      let z : Site → ↥(box L) ⊕ Bool := fun x => .inl (atSite L x)
      let w := spinCorrelation ν
      let α := Real.sqrt (density ν n)
      let β := Real.sqrt (density ν m)
      Factors G Finset.univ (.inr false) (.inr true) α β S z w K δ →
      |α / β * G.corr Finset.univ (.inr false) (.inr true) -
        wide (response S (fun i => α * G.corr Finset.univ (.inr false) (z i) / w i)
          (fun j => G.corr Finset.univ (z j) (.inr true) / β))| ≤ ε := by
  filter_upwards [l.reference hc he he' hk hd] with L hL
  let A := Finset.univ.filter fun i : ↥(box L) => latticeRadius i.val ≤ 3*n
  let B := Finset.univ.filter fun i : ↥(box L) =>
    m ≤ 2*latticeRadius i.val ∧ latticeRadius i.val ≤ m
  have ha : ∀ x ∉ A, boxDose ν p n f L x = 0 := by
    intro x hx
    by_contra h
    exact hx (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,boxDose_near p hf l.inner_pos h⟩)
  have hb : ∀ x ∉ B, boxDose ν p m g L x = 0 := by
    intro x hx
    by_contra h
    have hu := (dose_on ν p hg l.outer_pos h).2.le
    rw [one_mul] at hu
    exact hx (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,boxDose_far p hg l.outer_pos h,Nat.cast_le.mp hu⟩)
  dsimp only
  intro h
  refine hr.ghost (Grid.graph (box L)) _ _ (boxDose_nonneg ν p hf n L)
    (boxDose_nonneg ν p hg m L) (Real.sqrt_pos.mpr (density_pos ν l.inner_pos))
    (Real.sqrt_pos.mpr (density_pos ν l.outer_pos)) (hs L) (ht L) hk' A B ha hb
    (fun i : Fin N => evenShell (shellRadius n D i)) (atSite L) (spinCorrelation ν)
    (fun _ z _ => spin_pos ν z) h ?_
  intro u hu v hv
  have hv' := (Finset.mem_filter.mp hv).2
  exact hL u v (Finset.mem_filter.mp hu).2 hv'.1
    (mem_box_iff_latticeRadius_le.mpr hv'.2) _ _
    (boxDose_nonneg ν p hf n L) (boxDose_nonneg ν p hg m L)

end UniqueCFT.Fusion
end
