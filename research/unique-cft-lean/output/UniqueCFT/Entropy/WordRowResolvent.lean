module

public import UniqueCFT.Entropy.WordRowState
public import UniqueCFT.Entropy.Purification.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The optimization over the joint algebra separates into independent
matrix rows. Approximate row optimizers can be joined without increasing
their quadratic penalties. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} {Ω : H} {t : ℝ} (e : Chart F n)

theorem row_projection (Ω : H) (i : Fin n) (t : ℝ) (x : H →L[ℂ] H) :
    e.rowObjective Ω i t (e.unit i i * x) =
      2 * (inner ℂ (e.unit i i Ω) (x Ω)).re -
      (t * ‖e.unit i i (x Ω)‖ ^ 2 +
        e.spectrum.weights Ω i * ∑ j, ‖(star x) (e.unit i j Ω)‖ ^ 2) := by
  have hi : inner ℂ (e.unit i i Ω) (e.unit i i (x Ω)) =
      inner ℂ (e.unit i i Ω) (x Ω) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      e.unit_star, ← mul_apply_eq_comp, e.unit_mul, ite_eq_left rfl]
  have hj (j : Fin n) : (star (e.unit i i * x)) (e.unit i j Ω) =
      (star x) (e.unit i j Ω) := by
    rw [star_mul, e.unit_star, mul_apply_eq_comp, ← mul_apply_eq_comp (e.unit i i),
      e.unit_mul, ite_eq_left rfl]
  rw [rowObjective]
  simp only [hj, mul_apply_eq_comp, hi]

theorem le_projection (i : Fin n) (ht : 0 < t) (x : H →L[ℂ] H) :
    e.rowObjective Ω i t x ≤ e.rowObjective Ω i t (e.unit i i * x) := by
  rw [e.row_projection, rowObjective]
  exact sub_le_sub le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (e.projected_sq_le i _) ht.le) le_rfl)

theorem row_sum (hd : e.spectrum.Diagonal Ω) (hab : Apart F P) (t : ℝ) (u : Trial F P) :
    ∑ i, e.rowObjective Ω i t (e.unit i i * u.operator) = u.objective Ω t := by
  simp only [e.row_projection, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Complex.re_sum, ← sum_inner, ← sum_apply, e.sum_diag,
    one_apply_eq_self, e.projected_sq, ← e.reference_sq hd hab u, Trial.operator_apply,
    Trial.objective]

theorem row_sum_le (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω)
    (hab : Apart F P) (ht : 0 < t) (X : Fin n → ↥(join F P)) :
    ∑ i, e.rowObjective Ω i t (X i).val ≤ resolvent Ω F P t := by
  let y := ∑ i, e.unit i i * (X i).val
  have hy : y ∈ join F P := sum_mem fun i _ =>
    mul_mem (le_join_left _ _ (e.unit_mem i i)) (X i).property
  have hi (i : Fin n) : e.unit i i * y = e.unit i i * (X i).val := by
    unfold y
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, e.unit_mul, ite_eq_left rfl]
    · intro j _ h
      rw [← mul_assoc, e.unit_mul, ite_eq_right (Ne.symm h), zero_mul]
    · simp
  obtain ⟨u, hu⟩ := Trial.exists_operator (show Factor F from
    ⟨n, by
      intro hz
      subst n
      have he := e.sum_diag
      rw [Finset.univ_eq_empty, Finset.sum_empty] at he
      have hv := DFunLike.congr_fun he Ω
      change 0 = Ω at hv
      simp [← hv] at hΩ, ⟨e⟩⟩) hab hy
  refine le_trans ?_ (u.le_resolvent hΩ ht)
  rw [← e.row_sum hd hab t u, hu]
  exact Finset.sum_le_sum fun i _ => by rw [hi]; exact e.le_projection i ht _

theorem resolvent_eq_sum (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω)
    (hab : Apart F P) (ht : 0 < t) :
    resolvent Ω F P t = ∑ i, e.rowResolvent Ω P i t := by
  apply le_antisymm
  · apply ciSup_le
    intro u
    rw [← e.row_sum hd hab t u]
    exact Finset.sum_le_sum fun i _ => e.rowObjective_le i ht
      (mul_mem (le_join_left _ _ (e.unit_mem i i)) u.operator_mem)
  · apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / ((n : ℝ)+1)
    have hδ : 0 < δ := by unfold δ; positivity
    have hex (i : Fin n) : ∃ x : ↥(join F P),
        e.rowResolvent Ω P i t - δ < e.rowObjective Ω i t x.val := by
      let : Nonempty ↥(join F P) := ⟨⟨0, zero_mem _⟩⟩
      exact exists_lt_of_lt_ciSup (sub_lt_self _ hδ)
    choose X hx using hex
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (sub_lt_iff_lt_add.mp (hx i)).le)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hu
    refine hu.trans (add_le_add (e.row_sum_le hΩ hd hab ht X) ?_)
    unfold δ
    field_simp
    linarith

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
