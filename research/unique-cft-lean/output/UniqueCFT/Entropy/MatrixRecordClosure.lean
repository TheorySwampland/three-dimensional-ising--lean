module

public import UniqueCFT.Entropy.MatrixClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recovery within the block algebra of a measured register.
Both the rational cutoff and the selection of a common sequence
preserve the prescribed blocks at every index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open ContinuousLinearMap Filter TopologicalSpace MatrixCutoff Mutual
open scoped Topology Matrix Matrix.Norms.L2Operator

variable {H U : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {R : ∀ n, MatrixRepresentation (U n) (H n)} {J : ∀ n, E →L[ℝ] H n}
    {A L : ℕ → Type*} [∀ n, DecidableEq (L n)] {e : ∀ n, U n ≃ A n × L n}
    {x y : E →L[ℝ] E}

def RecordRecoverable (e : ∀ n, U n ≃ A n × L n)
    (R : ∀ n, MatrixRepresentation (U n) (H n))
    (J : ∀ n, E →L[ℝ] H n) (x : E →L[ℝ] E) : Prop :=
  ∃ X, (∀ n, readOn (e n) (X n) = X n) ∧ MatrixApproximation R J X x

namespace RecordRecoverable

theorem add (h : RecordRecoverable e R J x) (g : RecordRecoverable e R J y) :
    RecordRecoverable e R J (x + y) := by
  obtain ⟨X,hx,hX⟩ := h
  obtain ⟨Y,hy,hY⟩ := g
  exact ⟨_,fun n => by rw [readOn_add,hx,hy],hX.add hY⟩

theorem mul (h : RecordRecoverable e R J x) (g : RecordRecoverable e R J y) :
    RecordRecoverable e R J (x * y) := by
  obtain ⟨X,hx,hX⟩ := h
  obtain ⟨Y,hy,hY⟩ := g
  exact ⟨_,fun n => readOn_product (e n) (hx n) (hy n),hX.comp hY⟩

theorem star (h : RecordRecoverable e R J x) :
    RecordRecoverable e R J (adjoint x) := by
  obtain ⟨X,hx,hX⟩ := h
  exact ⟨_,fun n => by rw [readOn_transpose,hx],hX.transpose⟩

theorem smul (h : RecordRecoverable e R J x) (c : ℝ) :
    RecordRecoverable e R J (c • x) := by
  obtain ⟨X,hx,hX⟩ := h
  exact ⟨_,fun n => by rw [readOn_smul,hx],hX.smul c⟩

variable [SeparableSpace E]

theorem uniform_of_lt (h : RecordRecoverable e R J x) (hJ : ∀ n, ‖J n‖ ≤ 1)
    {K : ℝ} (hK : ‖x‖ < K) :
    ∃ Y, (∀ n, readOn (e n) (Y n) = Y n) ∧ (∀ n, ‖Y n‖ ≤ K) ∧ MatrixApproximation R J Y x := by
  obtain ⟨X,hx,hX⟩ := h
  have hk : 0 < K := (norm_nonneg _).trans_lt hK
  have hs : ‖K⁻¹ • x‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hk).le,inv_mul_lt_iff₀ hk,mul_one]
    exact hK
  obtain ⟨k,ht⟩ := (hX.smul K⁻¹).cut_sequence hJ hs
  have hu := ht.smul K
  rw [smul_inv_smul₀ hk.ne'] at hu
  refine ⟨_,fun n => ?_,fun n => ?_,hu⟩
  · have hc : readOn (e n) (K⁻¹ • X n) = K⁻¹ • X n := by rw [readOn_smul,hx]
    rw [readOn_smul,readOn_cut _ hc]
  rw [norm_smul,Real.norm_of_nonneg hk.le]
  exact mul_le_of_le_one_right hk.le (cut_norm _ _)

theorem select (e : ∀ n, U n ≃ A n × L n) (hJ : ∀ n, ‖J n‖ ≤ 1) {K : ℝ} (hk : 0 ≤ K)
    (he : ∀ D : Finset E, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ X : Matrix (U n) (U n) ℝ, readOn (e n) X = X ∧ ‖X‖ ≤ K ∧
        ∀ a ∈ D, WordNear J n x ((R n).action X) a ε) :
    ∃ X, (∀ n, readOn (e n) (X n) = X n) ∧ (∀ n, ‖X n‖ ≤ K) ∧ MatrixApproximation R J X x := by
  let ok (n : ℕ) (X : Matrix (U n) (U n) ℝ) := readOn (e n) X = X ∧ ‖X‖ ≤ K
  have hi (n) : ∃ X, ok n X ∧ ‖(R n).action X‖ ≤ K := by
    refine ⟨0,⟨?_,norm_zero.trans_le hk⟩,((R n).bound _).trans (norm_zero.trans_le hk)⟩
    ext i j
    simp [readOn_apply]
  have ha (D : Finset E) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∃ X, ok n X ∧ ‖(R n).action X‖ ≤ K ∧ ∀ a ∈ D, WordNear J n x ((R n).action X) a ε := by
    filter_upwards [he D ε hε] with n hn
    obtain ⟨X,hx,hb,ht⟩ := hn
    exact ⟨X,⟨hx,hb⟩,((R n).bound _).trans hb,ht⟩
  obtain ⟨X,hx,_,ht,hu⟩ := StrongAction.select (x := x) (fun n => (R n).action) ok hJ hk hi ha
  exact ⟨X,fun n => (hx n).1,fun n => (hx n).2,ht,hu⟩

theorem norm_closure (hJ : ∀ n, ‖J n‖ ≤ 1)
    (h : ∀ δ : ℝ, 0 < δ → ∃ y : E →L[ℝ] E, RecordRecoverable e R J y ∧ dist y x < δ) :
    ∃ X, (∀ n, readOn (e n) (X n) = X n) ∧
      (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ MatrixApproximation R J X x := by
  classical
  apply select e hJ (by positivity)
  intro D ε hε
  let B := (∑ a ∈ D, ‖a‖) + 1
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨y,hy,hδ⟩ := h (min 1 (ε / 2 / B)) (by positivity)
  rw [lt_min_iff] at hδ
  have hk : ‖y‖ < ‖x‖ + 1 := by
    have hu := norm_le_norm_sub_add y x
    rw [← dist_eq_norm] at hu
    linarith only [hu,hδ.1]
  obtain ⟨Y,hY,hb',ht⟩ := hy.uniform_of_lt hJ hk
  have hd (a) (ha : a ∈ D) :
      dist (y a) (x a) < ε / 2 ∧ dist (adjoint y a) (adjoint x a) < ε / 2 := by
    have hv : ‖a‖ ≤ B :=
      (Finset.single_le_sum (f := fun z : E => ‖z‖) (fun z _ => norm_nonneg z) ha).trans
        (le_add_of_nonneg_right one_pos.le)
    have hi := (mul_le_mul_of_nonneg_left hv (dist_nonneg (x := y) (y := x))).trans_lt
      ((lt_div_iff₀ hb).mp hδ.2)
    rw [dist_eq_norm] at hi
    rw [dist_eq_norm,dist_eq_norm,← sub_apply,← sub_apply,← map_sub]
    exact ⟨((y-x).le_opNorm _).trans_lt hi,
      ((adjoint (y-x)).le_opNorm _).trans_lt (by rwa [adjoint.norm_map])⟩
  filter_upwards [Recoverable.near ht hJ hε hd] with n hn
  exact ⟨Y n,hY n,hb' n,hn⟩

end RecordRecoverable
end UniqueCFT.Entropy.Kosaki
end
