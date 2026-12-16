module

public import UniqueCFT.Entropy.MatrixRecovery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Matrix approximants can be chosen uniformly bounded in the actual
matrix norm. The proof uses a rational cutoff and handles the transpose
at the same exponent. It applies to nonunital representations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open ContinuousLinearMap Filter TopologicalSpace MatrixCutoff
open scoped Topology Matrix Matrix.Norms.L2Operator

variable {H U : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {R : ∀ n, MatrixRepresentation (U n) (H n)} {J : ∀ n, E →L[ℝ] H n}
    {X : ∀ n, Matrix (U n) (U n) ℝ} {x : E →L[ℝ] E}

namespace MatrixRepresentation

theorem cut_distance {n : ℕ} (r : MatrixRepresentation (U n) (H n))
    (Y : Matrix (U n) (U n) ℝ) (k : ℕ) (v : H n) :
    dist (r.action (cut Y k) v) (r.action Y v) ≤ ‖r.action ((Yᵀ * Y) ^ (k + 1)) v‖ := by
  have he := congrArg (fun Z => r.action Z v) (sub_eq_iff_eq_add.mp (cut_error Y k))
  simp only [r.add, r.mul (cut Y k), add_apply, comp_apply] at he
  rw [dist_comm, dist_eq_norm, he, add_sub_cancel_right]
  exact ((r.action (cut Y k)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((r.bound _).trans (cut_norm Y k)))

end MatrixRepresentation

namespace MatrixApproximation

private theorem gram_small (hx : ‖x‖ < 1) (a : E) :
    Tendsto (fun k : ℕ => ‖(((adjoint x).comp x) ^ (k + 1)) a‖) atTop (𝓝 0) := by
  have hh : ‖(adjoint x).comp x‖ < 1 := by
    apply (opNorm_comp_le _ _).trans_lt
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.le).trans_lt hx
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hh).comp (tendsto_add_atTop_nat 1)
  have he := ht.norm.mul_const ‖a‖
  rw [norm_zero, zero_mul] at he
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_opNorm _ _) he

theorem cut_near (h : MatrixApproximation R J X x) (hJ : ∀ n, ‖J n‖ ≤ 1)
    (hx : ‖x‖ < 1) (a : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      dist ((R n).action (cut (X n) k) (J n a)) (J n (x a)) < ε := by
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [(gram_small hx a).eventually_lt_const hδ] with k hk
  have hs := StrongApproximation.self J a
  have hu := h.strong.act _ _ hs
  have hv := ((h.transpose.comp h).pow_succ k).strong.act _ _ hs
  unfold StrongApproximation at hu hv
  filter_upwards [hu.eventually_lt_const hδ, hv.eventually_lt_const hδ] with n hn hm
  let A := (((adjoint x).comp x) ^ (k + 1)) a
  let Y := ((X n)ᵀ * X n) ^ (k + 1)
  have hj : ‖J n A‖ ≤ ‖A‖ :=
    ((J n).le_opNorm A).trans (mul_le_of_le_one_left (norm_nonneg _) (hJ n))
  have hy := norm_le_norm_sub_add ((R n).action Y (J n a)) (J n A)
  refine (dist_triangle _ ((R n).action (X n) (J n a)) _).trans_lt ?_
  rw [dist_eq_norm ((R n).action (X n) (J n a))]
  have he := (R n).cut_distance (X n) k (J n a)
  change dist _ _ ≤ ‖(R n).action Y (J n a)‖ at he
  change ‖(R n).action Y (J n a) - J n A‖ < _ at hm
  change ‖A‖ < _ at hk
  linarith only [hk, hn, hm, hj, hy, he]

variable [SeparableSpace E]

theorem cut_sequence (h : MatrixApproximation R J X x) (hJ : ∀ n, ‖J n‖ ≤ 1)
    (hx : ‖x‖ < 1) :
    ∃ k : ℕ → ℕ, MatrixApproximation R J (fun n => cut (X n) (k n)) x := by
  have hc (n k : ℕ) := ((R n).bound (cut (X n) k)).trans (cut_norm _ _)
  have he (D : Finset E) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ k : ℕ,
      True ∧ ‖(R n).action (cut (X n) k)‖ ≤ 1 ∧ ∀ a ∈ D,
        WordNear J n x ((R n).action (cut (X n) k)) a ε := by
    have ha : ‖adjoint x‖ < 1 := (adjoint.norm_map _).trans_lt hx
    have hb : ∀ᶠ k in atTop, ∀ a ∈ D, ∀ᶠ n in atTop,
        WordNear J n x ((R n).action (cut (X n) k)) a ε := by
      rw [eventually_all_finset]
      intro a _
      filter_upwards [h.cut_near hJ hx a hε, h.transpose.cut_near hJ ha a hε] with k hk hk'
      filter_upwards [hk, hk'] with n hn hn'
      exact ⟨hn, by rwa [← MatrixRepresentation.transpose, cut_transpose]⟩
    obtain ⟨k, hk⟩ := hb.exists
    exact ((eventually_all_finset D).mpr hk).mono fun n hn => ⟨k, trivial, hc n k, hn⟩
  obtain ⟨k, _, _, hs, ht⟩ := StrongAction.select (x := x) (Z := fun _ => ℕ)
    (fun n k => (R n).action (cut (X n) k)) (fun _ _ => True) hJ zero_le_one
    (fun n => ⟨0, trivial, hc n 0⟩) he
  exact ⟨k, hs, ht⟩

theorem uniform_of_lt (h : MatrixApproximation R J X x) (hJ : ∀ n, ‖J n‖ ≤ 1)
    {K : ℝ} (hK : ‖x‖ < K) :
    ∃ Y, (∀ n, ‖Y n‖ ≤ K) ∧ MatrixApproximation R J Y x := by
  have hk : 0 < K := (norm_nonneg _).trans_lt hK
  have hs : ‖K⁻¹ • x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hk).le, inv_mul_lt_iff₀ hk, mul_one]
    exact hK
  obtain ⟨k, ht⟩ := (h.smul K⁻¹).cut_sequence hJ hs
  have hu := ht.smul K
  rw [smul_inv_smul₀ hk.ne'] at hu
  refine ⟨_, ?_, hu⟩
  intro n
  rw [norm_smul, Real.norm_of_nonneg hk.le]
  exact mul_le_of_le_one_right hk.le (cut_norm _ _)

theorem uniform (h : MatrixApproximation R J X x) (hJ : ∀ n, ‖J n‖ ≤ 1) :
    ∃ Y, (∀ n, ‖Y n‖ ≤ ‖x‖ + 1) ∧ MatrixApproximation R J Y x :=
  h.uniform_of_lt hJ (lt_add_of_pos_right _ one_pos)

end MatrixApproximation

end UniqueCFT.Entropy.Kosaki
end
