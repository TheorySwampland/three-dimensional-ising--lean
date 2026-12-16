module

public import UniqueCFT.Selection.FiniteArm.Transport
import UniqueCFT.Selection.PotentialEnvelope
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! At every quiet observation time a single radius label has a small
signed slope difference. The label is chosen in the original compact
square. Its displacement may depend on the observation index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Real Filter
open scoped Topology

variable {P : AngularProfile} {S W : ℝ → ℝ → ℝ} {x J : ℝ → ℝ}
    {B D K c r : ℝ} {T L k : ℕ → ℕ} {t : ℕ → ℝ}

theorem Transport.low_shift (h : Transport P S x J W B D K c r) (i : ℕ) (u : ℝ) :
    ∃ v ∈ Icc P.a P.b,
      π * (S (P.scale i) (u+v) - x (u+v)) ≤
        deriv (P.table i) u + K * P.scale i ^ r * (1+J u) := by
  have := labelSquare.probability P.bounds.width
  have he := P.admissible i
  have hm := labelSquare.interior P.a P.b
  rw [ae_iff] at hm
  obtain ⟨z,hz,hg⟩ := exists_notMem_null_le_integral (h.integrable _ he u) hm
  have hh : z.1 ∈ Ioo P.a P.b ∧ z.2 ∈ Ioo P.a P.b := not_not.mp hz
  have hd : π/2 * paired S x (P.scale i) u z ≤
      deriv (P.table i) u + K * P.scale i ^ r * (1+J u) := by
    have ht := h.derivative _ he u
    have hp : 0 ≤ P.penalty (P.scale i) u := P.bounds.penalty_nonneg P.density.pos P.kernel he u
    have hi := mul_le_mul_of_nonneg_left hg (half_pos pi_pos).le
    change π/2 * _ + c * W (P.scale i) u - _ ≤ deriv (P.table i) u - _ at ht
    linarith only [ht,hi,mul_nonneg h.gain.le (h.nonneg _ he u),mul_nonneg P.speed.le hp]
  unfold paired at hd
  rcases le_total (S (P.scale i) (u+z.1) - x (u+z.1))
      (S (P.scale i) (u+z.2) - x (u+z.2)) with h | h
  · exact ⟨z.1,Ioo_subset_Icc_self hh.1,by linarith only [hd,mul_le_mul_of_nonneg_left h pi_pos.le]⟩
  exact ⟨z.2,Ioo_subset_Icc_self hh.2,by linarith only [hd,mul_le_mul_of_nonneg_left h pi_pos.le]⟩

theorem Transport.shift_bound (h : Transport P S x J W B D K c r) {i : ℕ} {u v : ℝ}
    (hv : v ∈ Icc P.a P.b) (hs : K * P.scale i ^ r * B ≤ π/2)
    (hg : π * (S (P.scale i) (u+v) - x (u+v)) ≤
      deriv (P.table i) u + K * P.scale i ^ r * (1+J u)) :
    S (P.scale i) (u+v) - x (u+v) ≤
      (|deriv (P.table i) u| + K * P.scale i ^ r * B * (1+D)) / (π/2) := by
  have hp := h.envelope
  have hx := h.strip
  have hr := mul_nonneg h.cost (rpow_nonneg (P.admissible i).1.le r)
  have hn := mul_nonneg hr hp
  have hd := mul_nonneg hn (add_nonneg zero_le_one hx)
  rcases le_total (S (P.scale i) (u+v) - x (u+v)) 0 with hh|hh
  · exact hh.trans (div_nonneg (add_nonneg (abs_nonneg _) hd) (half_pos pi_pos).le)
  have hb := mul_le_mul_of_nonneg_left (h.dominates _ (P.admissible i) u v hv) hr
  rw [le_div_iff₀ (half_pos pi_pos)]
  linarith only [hg,hb,le_abs_self (deriv (P.table i) u),
    mul_le_mul_of_nonneg_right hs hh,mul_le_mul_of_nonneg_left (h.bounded (u+v)) hn]

theorem Transport.quiet_upper (h : Transport P S x J W B D K c r)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence P.table T L k t) :
    ∃ ξ : ℕ → ℝ, (∀ j, ξ j ∈ Icc P.a P.b) ∧ ∀ ε > 0, ∀ᶠ j in atTop,
      S (P.scale (k j)) (t j + ξ j) - x (t j + ξ j) < ε := by
  choose ξ ha hb using fun j => h.low_shift (k j) (t j)
  refine ⟨ξ,ha,?_⟩
  have hs := (((scale_power_tendsto_zero P h.exponent).comp hk).const_mul K).mul_const B
  rw [mul_zero,zero_mul] at hs
  have hu := (ht.small.abs.add (hs.mul_const (1+D))).div_const (π/2)
  rw [abs_zero,zero_mul,add_zero,zero_div] at hu
  intro ε he
  filter_upwards [hs.eventually_le_const (half_pos pi_pos),
    hu.eventually (gt_mem_nhds he)] with j hj hj'
  exact (h.shift_bound (ha j) hj (hb j)).trans_lt hj'

theorem Transport.quiet_shift (h : Transport P S x J W B D K c r)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence P.table T L k t)
    {A δ : ℝ} (hl : LateLower (fun ε u => S ε u - x u) P.η A δ) (hd : 0 < δ)
    (hm : ∀ u, AntitoneOn (fun ε => S ε u) (Ioc 0 P.η)) :
    ∃ ξ : ℕ → ℝ, (∀ j, ξ j ∈ Icc P.a P.b) ∧
      Tendsto (fun j => S (P.scale (k j)) (t j + ξ j) - x (t j + ξ j)) atTop (𝓝 0) := by
  obtain ⟨ξ,hξ,hu⟩ := h.quiet_upper hk ht
  refine ⟨ξ,hξ,tendsto_order.mpr ⟨?_,hu⟩⟩
  intro z hz
  have hv := ((scale_power_tendsto_zero P hd).const_mul A).neg
  rw [mul_zero, neg_zero] at hv
  obtain ⟨i,hi⟩ := (hv.eventually (lt_mem_nhds hz)).exists
  have he := P.admissible i
  filter_upwards [hk.eventually (eventually_ge_atTop i),
    ht.time.eventually (hl.shift P.a he.1)] with j hj hh
  have hx := (hi.trans_le (hh _ ⟨le_rfl, he.2⟩ _ (hξ j).1))
  exact hx.trans_le (sub_le_sub_right (hm _ (P.admissible _) he
    (P.antitone (Nat.cast_le.mpr hj))) _)

end UniqueCFT.Selection.FiniteArm
end
