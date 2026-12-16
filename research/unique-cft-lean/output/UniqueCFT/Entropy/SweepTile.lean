module

public import UniqueCFT.Entropy.TubeStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A ring of tangent rectangles covers the annulus with controlled area
excess. The radial width is enlarged by ε and the tangential length by one.
Both errors will later be removed by taking limits in the correct order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric
open scoped Real
variable {S : Finset Site → ℝ} {r w L ε θ : ℝ} {n : ℕ} {z : ℂ}

/-- Rotate a rectangle from radial and tangential coordinates into the plane. -/
def tile (r w L ε θ : ℝ) : Set ℂ :=
  rotation (Circle.exp (-θ)) ⁻¹' strip (L/2) (r-ε) (r+w)

theorem window_tile (r w L ε θ : ℝ) : Window (tile r w L ε θ) := by
  have ha := window_strip (L/2) (r-ε) (r+w)
  refine ⟨ha.measurable.preimage (rotation (Circle.exp (-θ))).continuous.measurable, ?_⟩
  obtain ⟨M,hM⟩ := ha.bounded.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨M,fun z hz => ?_⟩
  simpa only [LinearIsometryEquiv.norm_map] using hM (rotation (Circle.exp (-θ)) z) hz

theorem area_tile (r θ : ℝ) (hw : 0 ≤ w) (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    volume.real (tile r w L ε θ) = L * (w+ε) := by
  have he : strip (L/2) (r-ε) (r+w) =
      Complex.measurableEquivRealProd ⁻¹' (Ioo (r-ε) (r+w) ×ˢ Ioo (-(L/2)) (L/2)) := by
    ext z
    simp only [mem_strip, mem_preimage, Complex.measurableEquivRealProd_apply,
      mem_prod, mem_Ioo, abs_lt]
    tauto
  rw [measureReal_def, tile, (rotation (Circle.exp (-θ))).measurePreserving.measure_preimage
    (window_strip _ _ _).measurable.nullMeasurableSet, he,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, ← measureReal_def]
  change (volume.prod volume).real (Ioo (r-ε) (r+w) ×ˢ Ioo (-(L/2)) (L/2)) = _
  rw [measureReal_prod_prod, Real.volume_real_Ioo, Real.volume_real_Ioo,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem average_tile (hs : TranslationInvariant S) (r w L ε θ : ℝ) :
    average S (tile r w L ε θ) = stripCost S (w+ε) L := by
  rw [average_rotate S (window_strip (L/2) (r-ε) (r+w)) (window_tile _ _ _ _ _)
    (Circle.exp (-θ)) (fun _ => Iff.rfl)]
  let i : Circle := ⟨Complex.I, by
    change Complex.I ∈ sphere (0 : ℂ) 1
    rw [mem_sphere, dist_zero_right, Complex.norm_I]⟩
  apply average_rigid hs (window_strip _ _ _) (window_strip _ _ _)
    (Complex.mk (L/2) (-(r+(w-ε)/2))) i
  intro z
  simp only [mem_strip, rotation_apply, show (i : ℂ) = Complex.I from rfl, Complex.add_im,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, zero_sub, abs_lt]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Midpoint of the k-th angular cell, for 1 ≤ k ≤ n. -/
def tileAngle (n k : ℕ) : ℝ := -π + (2*(k : ℝ)-1)*π/n

theorem exists_tileAngle (hn : 0 < n) (z : ℂ) :
    ∃ k ∈ Finset.Icc 1 n, |z.arg - tileAngle n k| ≤ π/n := by
  let q := (z.arg + π) * n / (2*π)
  have hp := Real.pi_pos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h2 : 0 < 2*π := by linarith
  have hq : 0 < q := div_pos (mul_pos (by linarith [Complex.neg_pi_lt_arg z]) hn') h2
  have hq' : q ≤ n := by
    unfold q
    rw [div_le_iff₀ h2]
    linarith only [mul_le_mul_of_nonneg_right (Complex.arg_le_pi z) hn'.le]
  refine ⟨⌈q⌉₊, Finset.mem_Icc.mpr ⟨Nat.ceil_pos.mpr hq, Nat.ceil_le.mpr hq'⟩, ?_⟩
  have hl := Nat.le_ceil q
  have hu := Nat.ceil_lt_add_one hq.le
  change (z.arg + π) * n / (2*π) ≤ (⌈q⌉₊ : ℝ) at hl
  rw [div_le_iff₀ h2] at hl
  have hu' : (⌈q⌉₊ : ℝ) - 1 < (z.arg + π) * n / (2*π) := sub_lt_iff_lt_add.mpr hu
  rw [lt_div_iff₀ h2] at hu'
  rw [tileAngle, abs_le]
  constructor <;> field_simp <;> linarith only [hl,hu'.le]

private theorem rotation_arg (θ : ℝ) (z : ℂ) :
    rotation (Circle.exp (-θ)) z =
      (‖z‖ : ℂ) * Complex.exp (((z.arg - θ : ℝ) : ℂ) * Complex.I) := by
  rw [rotation_apply, Circle.coe_exp, sub_eq_add_neg, Complex.ofReal_add, add_mul,
    Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I, mul_comm]

/-- The two explicit error budgets are the tangent and radial errors of the
endpoint of an angular cell. -/
theorem mem_tile_of_angle (hn : 0 < n) (hz : z ∈ ball 0 (r+w) \ ball 0 r)
    (ha : |z.arg - θ| ≤ π/n) (hl : (r+w) * (π/n) ≤ L/2)
    (he : (r+w) * (π/n)^2 / 2 < ε) : z ∈ tile r w L ε θ := by
  rw [Set.mem_sdiff, mem_ball, mem_ball, dist_zero_right, not_lt] at hz
  rw [tile, mem_preimage, mem_strip, rotation_arg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  have hπ : 0 < π/n := div_pos Real.pi_pos (by exact_mod_cast hn)
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul, abs_of_nonneg (norm_nonneg z)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans ha) (norm_nonneg z)).trans_lt
      ((mul_lt_mul_of_pos_right hz.1 hπ).trans_le hl)
  · have h₁ := mul_le_mul_of_nonneg_left
      (Real.one_sub_sq_div_two_le_cos (x := z.arg - θ)) (norm_nonneg z)
    have h₂ := (sq_le_sq.mpr (ha.trans (le_abs_self _)))
    have h₃ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg z)
    have h₄ := mul_le_mul_of_nonneg_right hz.1.le (sq_nonneg (π/n))
    linarith only [h₁,h₃,h₄,hz.2,he]
  · exact (mul_le_of_le_one_right (norm_nonneg z) (Real.cos_le_one _)).trans_lt hz.1

end UniqueCFT.Entropy.Sweep
end
