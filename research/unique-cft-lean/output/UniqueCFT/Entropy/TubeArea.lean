module

public import UniqueCFT.Entropy.TubeRegion
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Area computations for disk and tube increments. In a straight sweep,
each horizontal slice with positive chord gains exactly the same length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric
variable {r t u : ℝ}

theorem window_ball (a : ℂ) (r : ℝ) : Window (ball a r) :=
  ⟨measurableSet_ball, isBounded_ball⟩

theorem area_ball (a : ℂ) (hr : 0 ≤ r) : volume.real (ball a r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, mul_comm]
  rfl

theorem area_shell (hr : 0 ≤ r) (ht : 0 ≤ t) :
    volume.real (ball (0 : ℂ) (r + t) \ ball 0 r) = t * (Real.pi * (2 * r + t)) := by
  rw [measureReal_sdiff (ball_subset_ball (le_add_of_nonneg_right ht)) measurableSet_ball
    isBounded_ball.measure_lt_top.ne, area_ball _ (add_nonneg hr ht), area_ball _ hr]
  ring

/-- A horizontal shear preserving the length of each slice preserves area. -/
theorem area_of_slices {A : Set ℂ} (ha : Window A) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ y : ℝ, ∃ l : ℝ, ∀ x : ℝ, Complex.mk x y ∈ A ↔
      |y| < r ∧ x ∈ Ico l (l + t)) :
    volume.real A = t * (2 * r) := by
  let f := A.indicator (1 : ℂ → ℝ) ∘ Complex.measurableEquivRealProd.symm
  have h1 : Integrable (A.indicator (1 : ℂ → ℝ)) :=
    (integrableOn_const ha.bounded.measure_lt_top.ne).integrable_indicator ha.measurable
  have hi : Integrable f (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr h1
  have he : volume.real A = ∫ p, f p ∂volume.prod volume := by
    rw [← integral_indicator_one ha.measurable,
      ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rfl
  rw [he, integral_prod_symm f hi]
  have hs (y : ℝ) :
      (∫ x, f (x,y)) = (Ioo (-r) r).indicator (fun _ => t) y := by
    obtain ⟨l,hl⟩ := h y
    by_cases hy : |y| < r
    · rw [indicator_of_mem (show y ∈ Ioo (-r) r from abs_lt.mp hy)]
      have he' (x : ℝ) : f (x,y) = (Ico l (l+t)).indicator (1 : ℝ → ℝ) x := by
        simp only [f, Function.comp_apply, Complex.measurableEquivRealProd_symm_apply,
          indicator, hl, hy, true_and, Pi.one_apply]
      simp_rw [he']
      rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico, add_sub_cancel_left,
        max_eq_left ht]
    · rw [indicator_of_notMem (show y ∉ Ioo (-r) r from mt abs_lt.mpr hy)]
      have he' (x : ℝ) : f (x,y) = 0 := by
        exact indicator_of_notMem (mt ((hl x).mp · |>.1) hy) _
      simp_rw [he']
      exact integral_zero _ _
  simp_rw [hs]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (by linarith), smul_eq_mul]
  ring

theorem area_tube_increment (hr : 0 ≤ r) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    volume.real (tube r 0 (u + t) \ tube r 0 u) = t * (2 * r) := by
  apply area_of_slices ((window_tube _ _ _).sdiff (window_tube _ _ _)) hr ht
  intro y
  refine ⟨u + chord r y, ?_⟩
  intro x
  simp only [Set.mem_sdiff, mem_tube, mem_Ico]
  constructor
  · rintro ⟨⟨hy,hx,hx'⟩,hn⟩
    exact ⟨hy,le_of_not_gt (fun h => hn ⟨hy,hx,h⟩),by linarith⟩
  · rintro ⟨hy,hx,hx'⟩
    exact ⟨⟨hy,by linarith [chord_pos hy],by linarith⟩,fun h => hx.not_gt h.2.2⟩

theorem ball_subset_tube (r : ℝ) (ht : 0 ≤ t) :
    ball (0 : ℂ) r ⊆ tube r 0 t := by
  simpa only [tube_singleton, Complex.ofReal_zero] using tube_mono le_rfl ht r (a := 0)

theorem tube_subset_ball (r : ℝ) (ht : 0 ≤ t) :
    tube r 0 t ⊆ ball (0 : ℂ) (r + t) := by
  intro z hz
  obtain ⟨a,⟨ha,ha'⟩,hp⟩ := (mem_tube_iff_exists ht).mp hz
  rw [Metric.mem_ball, dist_zero_right]
  have hb := norm_add_le (z - (a : ℂ)) (a : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at hb
  exact hb.trans_lt (add_lt_add_of_lt_of_le hp ha')

theorem area_tube_shell (hr : 0 ≤ r) (ht : 0 ≤ t) :
    volume.real (tube r 0 t \ ball 0 r) = t * (2 * r) := by
  simpa only [zero_add, tube_singleton, Complex.ofReal_zero] using
    area_tube_increment hr le_rfl ht

end UniqueCFT.Entropy.Sweep
end
