module

public import UniqueCFT.Analysis.Coupling.Positive
public import UniqueCFT.Analysis.Signed.Clip
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removing symmetric truncations from a coupled sequence of real
readings. The loss of squared norm controls the squared distance to each
truncation, with the same estimate for either sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open MeasureTheory Filter
open UniqueCFT.Coupling
open UniqueCFT.Signed (clip clip_bound clip_abs tendsto_clip)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem clip_error (k : ℕ) (x : ℝ) :
    (x - clip k x) ^ 2 ≤ x ^ 2 - (clip k x) ^ 2 := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  rcases le_total (k : ℝ) x with h | h
  · rw [clip, min_eq_left h, max_eq_right (neg_le_self hk)]
    nlinarith only [mul_nonneg hk (sub_nonneg.mpr h)]
  rw [clip, min_eq_right h]
  rcases le_total (-(k : ℝ)) x with h' | h'
  · rw [max_eq_right h', sub_self, sub_self, zero_pow (by decide : 2 ≠ 0)]
  rw [max_eq_left h']
  nlinarith only [mul_nonneg hk (sub_nonneg.mpr h')]

private theorem clip_distance {k : ℕ} {u v : Lp ℝ 2 P}
    (hv : v =ᵐ[P] fun x => clip k (u x)) :
    dist u v ^ 2 ≤ ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  have h (w : Lp ℝ 2 P) := norm_sq_eq (u := w) (F := ⇑w) EventuallyEq.rfl
  rw [dist_eq_norm, h (u - v), h u, h v,
    ← integral_sub (Lp.memLp u).integrable_sq (Lp.memLp v).integrable_sq]
  refine integral_mono_ae (Lp.memLp (u - v)).integrable_sq
    ((Lp.memLp u).integrable_sq.sub (Lp.memLp v).integrable_sq) ?_
  filter_upwards [hv, Lp.coeFn_sub u v] with x hx he
  simp only [he, Pi.sub_apply, hx]
  exact clip_error _ _

private theorem clip_norm_limit {u : Lp ℝ 2 P} {v : ℕ → Lp ℝ 2 P}
    (hv : ∀ k, v k =ᵐ[P] fun x => clip k (u x)) :
    Tendsto (fun k => ‖v k‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
  rw [norm_sq_eq (u := u) (F := ⇑u) EventuallyEq.rfl]
  simp_rw [fun k => norm_sq_eq (hv k)]
  refine tendsto_integral_of_dominated_convergence (fun x => (u x) ^ 2) ?_
    (Lp.memLp u).integrable_sq ?_ ?_
  · intro k
    have hc : Continuous (fun x => (clip k x) ^ 2) := by unfold clip; fun_prop
    exact hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  · intro k
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (clip_abs _ _)
  · exact Eventually.of_forall fun x => (tendsto_clip _).pow 2

/-- Strong convergence of every bounded truncation and convergence of the
second moments imply strong convergence of the original signed readings. -/
theorem tendsto_of_clips {u : ℕ → Lp ℝ 2 P} {v : Lp ℝ 2 P}
    (hs : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)))
    (hc : ∀ k : ℕ, ∃ (a : ℕ → Lp ℝ 2 P) (b : Lp ℝ 2 P),
      (∀ n, a n =ᵐ[P] fun x => clip k (u n x)) ∧
      (b =ᵐ[P] fun x => clip k (v x)) ∧ Tendsto a atTop (𝓝 b)) :
    Tendsto u atTop (𝓝 v) := by
  choose a b ha hb ht using hc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨k,hk⟩ := ((clip_norm_limit hb).eventually_const_lt
    (show ‖v‖ ^ 2 - (ε / 3) ^ 2 < ‖v‖ ^ 2 from sub_lt_self _ (sq_pos_of_pos hd))).exists
  have hk' : ‖v‖ ^ 2 - ‖b k‖ ^ 2 < (ε / 3) ^ 2 := by linarith only [hk]
  have hb' := (sq_lt_sq₀ dist_nonneg hd.le).mp ((clip_distance (hb k)).trans_lt hk')
  filter_upwards [(hs.sub ((ht k).norm.pow 2)).eventually_lt_const hk',
    Metric.tendsto_nhds.mp (ht k) _ hd] with n hn h₀
  have ha' := (sq_lt_sq₀ dist_nonneg hd.le).mp ((clip_distance (ha k n)).trans_lt hn)
  refine (dist_triangle4 _ (a k n) (b k) _).trans_lt ?_
  rw [dist_comm (b k)]
  linarith only [ha', hb', h₀]

end StressTensor.IsingIII.WardCharge.Observable
end
