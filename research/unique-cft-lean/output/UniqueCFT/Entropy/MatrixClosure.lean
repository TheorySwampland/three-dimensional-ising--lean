module

public import UniqueCFT.Entropy.MatrixUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recoverable real operators form a self-adjoint real algebra closed
under bounded strong-star approximation. The operator norm bound is
imposed on the finite matrices themselves. -/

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

/-- Simultaneous recovery of a limiting operator and its adjoint. -/
def Recoverable (R : ∀ n, MatrixRepresentation (U n) (H n))
    (J : ∀ n, E →L[ℝ] H n) (x : E →L[ℝ] E) : Prop :=
  ∃ X, MatrixApproximation R J X x

namespace Recoverable

variable {y : E →L[ℝ] E}

theorem add (h : Recoverable R J x) (g : Recoverable R J y) : Recoverable R J (x + y) := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := g
  exact ⟨_, hX.add hY⟩

theorem mul (h : Recoverable R J x) (g : Recoverable R J y) : Recoverable R J (x * y) := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := g
  exact ⟨_, hX.comp hY⟩

theorem star (h : Recoverable R J x) : Recoverable R J (adjoint x) := by
  obtain ⟨X, hX⟩ := h
  exact ⟨_, hX.transpose⟩

theorem smul (h : Recoverable R J x) (c : ℝ) : Recoverable R J (c • x) := by
  obtain ⟨X, hX⟩ := h
  exact ⟨_, hX.smul c⟩

theorem near (h : MatrixApproximation R J X y) (hJ : ∀ n, ‖J n‖ ≤ 1)
    {D : Finset E} {ε : ℝ} (hε : 0 < ε)
    (hy : ∀ a ∈ D, dist (y a) (x a) < ε / 2 ∧ dist (adjoint y a) (adjoint x a) < ε / 2) :
    ∀ᶠ n in atTop, ∀ a ∈ D, WordNear J n x ((R n).action (X n)) a ε := by
  rw [eventually_all_finset]
  intro a ha
  have ht := StrongApproximation.self J a
  have h₁ := h.strong.act _ _ ht
  have h₂ := h.strongAdjoint.act _ _ ht
  unfold StrongApproximation at h₁ h₂
  filter_upwards [h₁.eventually_lt_const (half_pos hε),
    h₂.eventually_lt_const (half_pos hε)] with n hn hn'
  have hu (v : H n) (b c : E) (hv : ‖v - J n b‖ < ε / 2)
      (hd : dist b c < ε / 2) : dist v (J n c) < ε := by
    have hh := ((J n).dist_le_opNorm b c).trans (mul_le_of_le_one_left dist_nonneg (hJ n))
    rw [← dist_eq_norm] at hv
    exact (dist_triangle _ (J n b) _).trans_lt
      ((add_lt_add hv (hh.trans_lt hd)).trans_eq (add_halves _))
  exact ⟨hu _ _ _ hn (hy a ha).1, hu _ _ _ hn' (hy a ha).2⟩

variable [SeparableSpace E]

theorem uniform (h : Recoverable R J x) (hJ : ∀ n, ‖J n‖ ≤ 1) :
    ∃ X, (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ MatrixApproximation R J X x := by
  obtain ⟨X, hX⟩ := h
  exact hX.uniform hJ

theorem bounded_closure (hJ : ∀ n, ‖J n‖ ≤ 1) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ D : Finset E, ∀ ε : ℝ, 0 < ε → ∃ y : E →L[ℝ] E,
      Recoverable R J y ∧ ‖y‖ ≤ K ∧
      ∀ a ∈ D, dist (y a) (x a) < ε ∧ dist (adjoint y a) (adjoint x a) < ε) :
    Recoverable R J x := by
  have hK : 0 ≤ K + 1 := by positivity
  have hi (n) : ∃ X : Matrix (U n) (U n) ℝ, ‖X‖ ≤ K + 1 ∧ ‖(R n).action X‖ ≤ K + 1 :=
    ⟨0, norm_zero.trans_le hK, ((R n).bound _).trans (norm_zero.trans_le hK)⟩
  have he (D : Finset E) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∃ X : Matrix (U n) (U n) ℝ, ‖X‖ ≤ K + 1 ∧ ‖(R n).action X‖ ≤ K + 1 ∧
        ∀ a ∈ D, WordNear J n x ((R n).action X) a ε := by
    obtain ⟨y, hy, hB, ha⟩ := h D _ (half_pos hε)
    obtain ⟨X, hX, hx⟩ := hy.uniform hJ
    filter_upwards [near hx hJ hε ha] with n hn
    have hb := (hX n).trans (add_le_add hB le_rfl)
    exact ⟨X n, hb, ((R n).bound _).trans hb, hn⟩
  obtain ⟨Y, _, _, hY, hA⟩ := StrongAction.select (x := x)
    (fun n => (R n).action) (fun _ X => ‖X‖ ≤ K + 1) hJ hK hi he
  exact ⟨Y, hY, hA⟩

theorem norm_closure (hJ : ∀ n, ‖J n‖ ≤ 1)
    (h : ∀ δ : ℝ, 0 < δ → ∃ y : E →L[ℝ] E, Recoverable R J y ∧ dist y x < δ) :
    Recoverable R J x := by
  classical
  apply bounded_closure hJ (K := ‖x‖ + 1) (by positivity)
  intro D ε hε
  let B := (∑ a ∈ D, ‖a‖) + 1
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨y, hy, hδ⟩ := h (min 1 (ε / B)) (by positivity)
  rw [lt_min_iff] at hδ
  refine ⟨y, hy, ?_, fun a ha => ?_⟩
  · have hu := norm_le_norm_sub_add y x
    rw [← dist_eq_norm] at hu
    linarith only [hu, hδ.1]
  have hv : ‖a‖ ≤ B :=
    (Finset.single_le_sum (f := fun z : E => ‖z‖) (fun z _ => norm_nonneg z) ha).trans (le_add_of_nonneg_right one_pos.le)
  have hi := (mul_le_mul_of_nonneg_left hv (dist_nonneg (x := y) (y := x))).trans_lt
    ((lt_div_iff₀ hb).mp hδ.2)
  rw [dist_eq_norm] at hi
  rw [dist_eq_norm, dist_eq_norm, ← sub_apply, ← sub_apply, ← map_sub]
  exact ⟨((y-x).le_opNorm _).trans_lt hi,
    ((adjoint (y-x)).le_opNorm _).trans_lt (by rwa [adjoint.norm_map])⟩

end Recoverable

end UniqueCFT.Entropy.Kosaki
end
