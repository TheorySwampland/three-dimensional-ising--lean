module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.MonotoneConvergence

/-! Powers of a self-adjoint compression of an orthogonal projection.
The elementary energy inequality below gives strong convergence to zero
when the compression has no fixed vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The difference of consecutive iterates is controlled by the drop in
squared norm. -/
def Firm (T : E →L[ℂ] E) : Prop :=
  ∀ x, ‖T x‖^2 + ‖x - T x‖^2 ≤ ‖x‖^2

variable {T : E →L[ℂ] E}

omit [CompleteSpace E] in
theorem Firm.sub (h : Firm T) : Firm (1 - T) := by
  intro x
  rw [sub_apply, one_apply_eq_self, sub_sub_cancel, add_comm]
  exact h x

omit [CompleteSpace E] in
theorem Firm.contract (h : Firm T) (x : E) : ‖T x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (h x))

omit [CompleteSpace E] in
theorem Firm.iterate_contract (h : Firm T) (n : ℕ) (x : E) : ‖(T^n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ' T n, mul_apply_eq_comp]
    exact (h.contract _).trans ih

omit [CompleteSpace E] in
theorem Firm.drop (h : Firm T) (x : E) :
    Tendsto (fun n : ℕ => (T^n) ((1-T) x)) atTop (𝓝 0) := by
  let a (n : ℕ) := ‖(T^n) x‖^2
  have hm : Antitone a := by
    refine antitone_nat_of_succ_le fun n => ?_
    unfold a
    rw [pow_succ' T n, mul_apply_eq_comp]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.contract _) _
  have hb : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  have ht := tendsto_atTop_ciInf hm hb
  have hz := ht.sub (ht.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hz
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : Tendsto (fun n : ℕ => ‖(T^n) ((1-T) x)‖^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hz
    change _ ≤ a n - a (n+1)
    unfold a
    rw [sub_apply, one_apply_eq_self, map_sub, ← mul_apply_eq_comp, ← pow_succ,
      pow_succ' T n, mul_apply_eq_comp]
    exact le_sub_iff_add_le'.mpr (h _)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he.sqrt

theorem Firm.tendsto_zero (h : Firm T) (hs : IsSelfAdjoint T)
    (hfix : ∀ x, T x = x → x = 0) (x : E) :
    Tendsto (fun n : ℕ => (T^n) x) atTop (𝓝 0) := by
  have hd : DenseRange (1 - T : E →L[ℂ] E) := by
    change Dense (LinearMap.range (1 - T : E →L[ℂ] E).toLinearMap : Set E)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
      ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint,
      ((IsSelfAdjoint.one _).sub hs).star_eq]
    have hk : (1 - T : E →L[ℂ] E).toLinearMap.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      exact hfix _ (sub_eq_zero.mp (show y - T y = 0 from hy)).symm
    rw [hk]
    exact Submodule.bot_orthogonal_eq_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (h.drop y) _ (half_pos hε)] with n hn
  refine (dist_triangle _ ((T^n) ((1-T) y)) _).trans_lt ?_
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at hy
  exact (add_lt_add ((h.iterate_contract n _).trans_lt hy) hn).trans_eq (add_halves _)

end UniqueCFT.Modular
end
