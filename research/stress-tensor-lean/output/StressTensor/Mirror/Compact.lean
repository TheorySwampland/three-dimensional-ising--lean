module

public import StressTensor.Mirror.Line
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Qualitative compactness suffices at a fixed block ratio

Pass a *pair* of moving unit inputs to a common limiting Hilbert space.
Only the norms of the retained output and the scalar differences of
the two outputs need to converge. This yields a uniform fitting estimate
on the original lattice without any quantitative convergence rate.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter NormedSpace
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Normalized input condition at a single radius and the corresponding
transfer. Elements of S have norm at most one. -/
def BlockFit (S : Set E) (T : E →L[ℝ] E) (α β : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, α ≤ ‖T v‖ → ∃ d : ℝ, ‖T u - d • T v‖ ≤ β

/-- Convergence of the pair through a common comparison at a fixed
ratio. The two limit vectors may depend on the chosen subsequence. -/
def PairLimit (S : ℝ → Set E) (T : ℝ → E →L[ℝ] E)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (M ε : ℝ) : Prop :=
  ∀ (t : ℕ → ℝ), Tendsto t atTop atTop →
    ∀ (u v : ℕ → E), (∀ j, u j ∈ S (t j)) → (∀ j, v j ∈ S (t j)) →
    ∃ (k : ℕ → ℕ) (x y : H), Tendsto k atTop atTop ∧
      PairApprox x y 1 1 M ε ∧
      Tendsto (fun j => ‖T (t (k j)) (v (k j))‖) atTop (𝓝 ‖y‖) ∧
      ∀ d : ℝ, Tendsto (fun j => ‖T (t (k j)) (u (k j)) - d • T (t (k j)) (v (k j))‖)
        atTop (𝓝 ‖x - d • y‖)

variable {S : ℝ → Set E} {T : ℝ → E →L[ℝ] E} {M ε α β : ℝ}

theorem PairLimit.eventually_fit (h : PairLimit S T H M ε)
    (he : 0 ≤ ε) (ha : ε < α) (hb : fitRate M α ε < β) :
    ∀ᶠ t : ℝ in atTop, BlockFit (S t) (T t) α β := by
  by_contra hbad
  obtain ⟨t, ht, ht'⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  simp only [BlockFit] at ht'
  push Not at ht'
  choose u hu v hv hret herr using ht'
  obtain ⟨k, x, y, _, hline, hy, hpair⟩ := h t ht u v hu hv
  have hlo : α * 1 ≤ ‖y‖ := by
    rw [mul_one]
    exact ge_of_tendsto hy (Eventually.of_forall fun j => hret (k j))
  obtain ⟨d, hd⟩ := hline.fit one_pos he ha hlo
  rw [mul_one] at hd
  obtain ⟨j, hj⟩ := ((hpair d).eventually_lt_const (hd.trans_lt hb)).exists
  exact (herr (k j) d).not_ge hj.le

/-- Clear both normalizations after fitting unit inputs. Zero residuals
are allowed, even if the two vectors agree already at the inner shell. -/
theorem BlockFit.residual {A : Set E} {U : E →L[ℝ] E} (h : BlockFit A U α β)
    {x y : E} (hx : normalize x ∈ A) (hy : normalize y ∈ A) (hpos : 0 < ‖y‖)
    (hret : α * ‖y‖ ≤ ‖U y‖) :
    ∃ d : ℝ, ‖U x - d • U y‖ ≤ β * ‖x‖ := by
  have hlow : α ≤ ‖U (normalize y)‖ := by
    rw [NormedSpace.normalize, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_eq_div]
    exact (le_div_iff₀ hpos).mpr hret
  obtain ⟨d, hd⟩ := h _ hx _ hy hlow
  refine ⟨‖x‖ * (d * ‖y‖⁻¹), ?_⟩
  have heq : ‖x‖ • (U (normalize x) - d • U (normalize y)) =
      U x - (‖x‖ * (d * ‖y‖⁻¹)) • U y := by
    rw [smul_sub, ← map_smul, norm_smul_normalize, NormedSpace.normalize, map_smul, smul_smul d, smul_smul]
  rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm β]
  exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

end StressTensor.Mirror
end
