module

public import StressTensor.Affine.Edge.Mask

/-! At comparable grid scales a single power estimate with d = 27 and
L = 3 controls both experiments, including partial boundary cells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open Filter QFTModel.Ising3D Exchange Translation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le)
open UniqueCFT.Overlap (varianceScale)

theorem geometry_outer (ν : CriticalState) : ∀ᶠ t : ℕ in atTop,
    ∀ {R : ℝ} {n r u : ℕ} {p x y : Site} {b : Site → ℝ} {S : Finset ↥(outerBox R)},
      64*(t:ℝ) ≤ R → R/t ≤ (t:ℝ)^exponent → t ≤ 3*n → t ≤ 3*r → t ≤ 3*u →
      OnCoarseGrid (outerBox R) n p b → GridMask (outerBox R) r x u y S →
      (∀ i, b i ^ 2 ≤ 27 / varianceScale ν t) →
      ∀ e : Fin 3, Geometry ν 27 3 t (8*(R/t)) (outerBox R) 0 b S e := by
  filter_upwards [geometry, eventually_ge_atTop 1] with t h ht
  intro R n r u p x y b S hR hM hn hr hu hb hS hsig e
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht'
  have hl := Nat.lt_floor_add_one (R/4)
  have hu' := Nat.floor_le (by linarith : 0 ≤ R/4)
  have hm : 1 ≤ R/t := (le_div_iff₀ ht₀).mpr (by linarith)
  have he : R/t*t = R := div_mul_cancel₀ _ ht₀.ne'
  refine h hm hM ?_ ?_ (region_box ⌊R/4⌋₊) ?_ hn hr hu hb hS (by norm_num) hsig e
  · exact_mod_cast (show (t:ℝ) ≤ 2*⌊R/4⌋₊+1 by linarith)
  · rw [he]
    push_cast
    linarith
  intro i hi
  rw [sub_zero, he]
  have hi' : (latticeRadius i:ℝ) ≤ ⌊R/4⌋₊ := by
    exact_mod_cast mem_box_iff_latticeRadius_le.mp hi
  linarith

/-- Mismatched observation and visibility grids. -/
theorem geometry_grid (ν : CriticalState) : ∀ᶠ t : ℕ in atTop,
    ∀ (s : ℕ) (R : ℝ), s ≤ t → t ≤ 3*s → 64*(t:ℝ) ≤ R → R/t ≤ (t:ℝ)^exponent →
      ∀ (x y : Site) (P : Finset (Label (outerBox R) s x))
        (Q : Finset (Label (outerBox R) t y)) (e : Fin 3),
      Geometry ν 27 3 t (8*(R/t)) (outerBox R) 0 (strength ν s)
        (visible (outerBox R) (label (outerBox R) s x) P ∩
          visible (outerBox R) (label (outerBox R) t y) Q) e := by
  filter_upwards [geometry_outer ν, eventually_ge_atTop 1] with t h ht
  intro s R hs hts hR hM x y P Q e
  exact h hR hM hts hts (by omega : t ≤ 3*t)
    (constant_grid (outerBox R) s x _) (intersection_mask P Q) (strength_sq ν ht hs hts) e

/-- The interpolation field and the visibility grid may have independent
centers, even though they have the same spacing. -/
theorem geometry_precision (ν : CriticalState) : ∀ᶠ t : ℕ in atTop,
    ∀ (s : ℕ) (R : ℝ), s ≤ t → t ≤ 3*s → 64*(t:ℝ) ≤ R → R/t ≤ (t:ℝ)^exponent →
      ∀ (x y : Site) (P : Finset (Label (outerBox R) t x))
        (Q : Finset (Label (outerBox R) t y)) (e : Fin 3),
      Geometry ν 27 3 t (8*(R/t)) (outerBox R) 0
        (level (label (outerBox R) t y) (low ν s t) (high ν s t) Q)
        (visible (outerBox R) (label (outerBox R) t x) P) e := by
  filter_upwards [geometry_outer ν, eventually_ge_atTop 1] with t h ht
  intro s R hs hts hR hM x y P Q e
  have he : t ≤ 3*t := by omega
  exact h hR hM he he he (level_grid _ _ Q) (visible_mask P) (precision_sq ν ht hs hts Q) e

end StressTensor.Affine.Edge
end
