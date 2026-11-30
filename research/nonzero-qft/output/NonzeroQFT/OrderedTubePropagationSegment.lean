module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! Rectangular neighborhoods for complex lines through an open convex domain. -/

@[expose] public section
namespace NonzeroQFT

open Set

/-- Complex lines near the segment from `c` to `z` share a closed rectangle within `U`.
The bottom edge of each rectangle maps into the prescribed ball about `c`. -/
theorem exists_complex_line_rectangle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    {c z : E} (hc : c ∈ U) (hz : z ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ a T δ : ℝ, 0 < a ∧ 1 < T ∧ 0 < δ ∧
      ∀ y ∈ Metric.ball z δ, ∀ w : ℂ, w.re ∈ Icc (-a) a → w.im ∈ Icc 0 T →
        c + w • ((-Complex.I) • (y - c)) ∈ U ∧
          (w.im = 0 → c + w • ((-Complex.I) • (y - c)) ∈ Metric.ball c r) := by
  let f (p : E × ℂ) : E := c + p.2 • ((-Complex.I) • (p.1 - c))
  have hf : Continuous f := continuous_const.add
    (continuous_snd.smul (continuous_const.smul (continuous_fst.sub continuous_const)))
  let curve (t : ℝ) : E × ℂ := (z, (t : ℂ) * Complex.I)
  have hcurve : Continuous curve :=
    continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
  have hsub : curve '' Icc 0 1 ⊆ f ⁻¹' U := by
    rintro _ ⟨t, ht, rfl⟩
    change c + ((t : ℂ) * Complex.I) • ((-Complex.I) • (z - c)) ∈ U
    have hscalar : (t : ℂ) * Complex.I * (-Complex.I) = (t : ℂ) := by
      rw [mul_assoc]
      simp [Complex.I_mul_I]
    rw [← mul_smul, hscalar]
    exact hconv.add_smul_sub_mem hc hz ht
  obtain ⟨ε, hε, hthick⟩ := (isCompact_Icc.image hcurve).exists_thickening_subset_open
    (hU.preimage hf) hsub
  have hbase : (z, (0 : ℂ)) ∈ f ⁻¹' Metric.ball c r := by
    simpa [f] using (Metric.mem_ball_self hr : c ∈ Metric.ball c r)
  obtain ⟨ρ, hρ, hbottom⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hf) _ hbase
  let δ := min ε ρ
  have hδ : 0 < δ := lt_min hε hρ
  let a := δ / 3
  have ha : 0 < a := div_pos hδ (by norm_num)
  refine ⟨a, 1 + a, δ, ha, lt_add_of_pos_right _ ha, hδ, ?_⟩
  intro y hy w hwr hwi
  have hwr' : |w.re| ≤ a := abs_le.mpr hwr
  have hy' : dist y z < δ := Metric.mem_ball.mp hy
  let t := min w.im 1
  have ht : t ∈ Icc 0 1 := ⟨le_min hwi.1 zero_le_one, min_le_right _ _⟩
  have him : |w.im - t| ≤ a := by
    by_cases hw : w.im ≤ 1
    · simpa [t, min_eq_left hw] using ha.le
    · rw [show t = 1 from min_eq_right (le_of_not_ge hw), abs_of_nonneg (by linarith)]
      linarith [hwi.2]
  have hw' : dist w (curve t).2 < δ := by
    rw [dist_eq_norm]
    calc
      ‖w - (curve t).2‖ ≤ |w.re| + |w.im - t| := by
        simpa [curve, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] using
          Complex.norm_le_abs_re_add_abs_im (w - (curve t).2)
      _ ≤ a + a := add_le_add hwr' him
      _ < δ := by dsimp [a]; linarith
  have hnear : dist (y, w) (curve t) < δ := max_lt hy' hw'
  refine ⟨hthick (Metric.mem_thickening_iff.mpr ⟨curve t, ⟨t, ht, rfl⟩,
    hnear.trans_le (min_le_left _ _)⟩), ?_⟩
  intro hzero
  have hwzero : dist w 0 < δ := by simpa [curve, t, hzero] using hw'
  have hnearZero : dist (y, w) (z, 0) < ρ :=
    (max_lt hy' hwzero).trans_le (min_le_right _ _)
  exact hbottom (Metric.mem_ball.mpr hnearZero)

end NonzeroQFT
end
