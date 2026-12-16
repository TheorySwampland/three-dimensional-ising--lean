module

public import UniqueCFT.Analysis.Modular.Core
public import UniqueCFT.Analysis.Modular.WeightedError
public import UniqueCFT.Analysis.Modular.BoundedOrbit
import Mathlib.Tactic.Module

/-! A weighted projection on the Tomita graph. Singular-value truncation
ensures that approximating algebra elements can be kept uniformly bounded
in operator norm without increasing the objective. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter ClosedSubmodule Singular
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {S : StandardSubspace E} {q R : ℝ}
    {x y z : E} {B : E →L[ℂ] E}

private theorem normal (hg : Graph S x y) (q : ℝ) (z : E) :
    ⟪x, q^2 • (z - transform S z)⟫_ℝ = q^2 * ⟪y, flip S z⟫_ℝ := by
  rw [real_inner_smul_right, ← flip_symm, hg.equation, inner_sub_left,
    transform_symm_real, inner_sub_right]

theorem weighted_pythagoras (hg : Graph S x y) (hz : B Ω =
    transform S z + q^2 • (z - transform S z)) :
    ‖x - B Ω‖^2 + q^2 * ‖y‖^2 =
    (‖transform S z - B Ω‖^2 + q^2 * ‖flip S z‖^2) +
      (‖x - transform S z‖^2 + q^2 * ‖y - flip S z‖^2) := by
  let u := x - transform S z
  let v := y - flip S z
  let w := q^2 • (z - transform S z)
  have hn : ⟪u,w⟫_ℝ = q^2 * ⟪v,flip S z⟫_ℝ :=
    normal (hg.sub (transform_graph S z)) q z
  rw [hz]
  change ‖x - (transform S z + w)‖^2 + q^2 * ‖y‖^2 =
    (‖transform S z - (transform S z + w)‖^2 + q^2 * ‖flip S z‖^2) +
      (‖u‖^2 + q^2 * ‖v‖^2)
  rw [show x - (transform S z + w) = u - w by unfold u; abel,
    show transform S z - (transform S z + w) = -w by abel, norm_neg, norm_sub_sq_real]
  conv_lhs => rhs; rhs; rw [show y = v + flip S z by unfold v; abel, norm_add_sq_real]
  rw [hn]
  ring

/-- Solve the weighted projection equation on a bounded commutant
vector. The displayed hypothesis is a bounded linear equation in z. -/
theorem weighted_projection (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hB : B ∈ M.commutant) (hq : 0 < q) (hR : 0 < R) (hr : ‖B‖ ≤ R * q)
    (hz : B Ω = transform (standard h h') z +
      q ^ 2 • (z - transform (standard h h') z)) :
    ∃ A ∈ M, ‖A‖ ≤ R ∧ A Ω = transform (standard h h') z := by
  let T := standard h h'
  obtain ⟨X,hX,ht,ht'⟩ := graph_approx h h' (transform_graph T z)
  let Y (n : ℕ) := cut (X n) R
  have hm (n) : Y n ∈ M := cut_mem (hX n) R
  have hb (n) : ‖Y n‖ ≤ R := cut_bound _ hR
  have hle (n : ℕ) : ‖Y n Ω - transform T z‖^2 ≤
      ‖X n Ω - transform T z‖^2 + q^2 * ‖star (X n) Ω - flip T z‖^2 := by
    have hc : ‖Y n Ω - B Ω‖^2 + q^2 * ‖star (Y n) Ω‖^2 ≤
        ‖X n Ω - B Ω‖^2 + q^2 * ‖star (X n) Ω‖^2 :=
      truncate_objective (hX n) hB hR hq hr Ω
    rw [weighted_pythagoras (local_graph h h' (hm n)) hz,
      weighted_pythagoras (local_graph h h' (hX n)) hz] at hc
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (sq_nonneg _))).trans (le_of_add_le_add_left hc)
  have hv : Tendsto (fun n => Y n Ω) atTop (𝓝 (transform T z)) := by
    have hu := ((ht.sub_const (transform T z)).norm.pow 2).add
      (((ht'.sub_const (flip T z)).norm.pow 2).const_mul (q^2))
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hu
    have ha := squeeze_zero (fun n => sq_nonneg _) hle hu
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ha.sqrt
  obtain ⟨A,hA,ha,he,_⟩ := limit_of_vacuum h' hm hR.le hb hv
  exact ⟨A,hA,ha,he⟩

end UniqueCFT.Modular
end
