module

public import UniqueCFT.Geometry.Sector.Corners
public import UniqueCFT.Geometry.Sector.Level.Smooth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A sufficiently steep common quadratic majorizes both separated
inward changes from a positive constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open scoped Topology

variable {c a b : ℝ} {p q : Point} {F : Profile}

variable {d z η : ℝ} {V : Profile}

private theorem roof_bound (hc : 0 < c) (hd : 0 < d) (he : 0 < η)
    {y : ℝ} (hy : η ≤ |y-z|) : d ≤ parabola (d/η^2) z c y := by
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hy 2)
    (show 0 ≤ d/η^2 by positivity)
  rw [sq_abs,div_mul_cancel₀ _ (by positivity : η^2 ≠ 0)] at hu
  exact hu.trans (le_add_of_nonneg_left hc.le)

theorem inward_corners (hc : 0 < c) (he : 0 < η) (hf : Level.Band c d F)
    (hg : Level.Band c d V) (ha : Continuous F) (hb : Continuous V)
    (hl : ∀ y, z-η ≤ y → F y = c) (hr : ∀ y, y ≤ z+η → V y = c) :
    Corners c (d/η^2) z (F ⊔ V) V F (const c) := by
  have hd : 0 < d := hc.trans_le ((hf.bounds z).1.trans (hf.bounds z).2)
  have ht : 0 < d / η^2 := by positivity
  have h₀ : Fits c (d/η^2) z (const c) :=
    ⟨continuous_const,fun _ => le_rfl,(Fits.roof ht c z).lower⟩
  have h₁ : Fits c (d/η^2) z F := by
    refine ⟨ha,fun y => (hf.bounds y).1,fun y => ?_⟩
    rcases le_total (z-η) y with h|h
    · rw [hl y h]
      exact h₀.upper y
    · exact (hf.bounds y).2.trans (roof_bound hc hd he (by linarith only [h,neg_le_abs (y-z)]))
  have h₂ : Fits c (d/η^2) z V := by
    refine ⟨hb,fun y => (hg.bounds y).1,fun y => ?_⟩
    rcases le_total y (z+η) with h|h
    · rw [hr y h]
      exact h₀.upper y
    · exact (hg.bounds y).2.trans (roof_bound hc hd he (by linarith only [h,le_abs_self (y-z)]))
  have hl' (y : ℝ) (hy : z ≤ y) := hl y ((sub_le_self _ he.le).trans hy)
  have hr' (y : ℝ) (hy : y ≤ z) := hr y (hy.trans (le_add_of_nonneg_right he.le))
  refine ⟨⟨ha.sup hb,fun y => (h₁.lower y).trans le_sup_left,sup_le h₁.upper h₂.upper⟩,
    h₂,h₁,h₀,?_,hr',?_,hl'⟩
  · intro y hy
    rw [Pi.sup_apply,hr' y hy,sup_eq_left.mpr (h₁.lower y)]
  · intro y hy
    rw [Pi.sup_apply,hl' y hy,sup_eq_right.mpr (h₂.lower y)]

end UniqueCFT.Geometry.Sector
end
