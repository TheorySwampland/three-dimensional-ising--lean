module

public import UniqueCFT.Entropy.FiniteChain.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Independent approximate optimizers for the uniformly weighted rows
assemble to a single operator in the join. Projecting each trial onto
its matrix row preserves the adjoint penalty. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} {Ω : H} {t : ℝ} (e : Chart F n)

theorem uniform_projection (Ω : H) (i : Fin n) (t : ℝ) (X : H →L[ℂ] H) :
    e.uniformObjective Ω i t (e.unit i i * X) =
      2 * (inner ℂ (e.unit i i Ω) (X Ω)).re -
      (t * ‖e.unit i i (X Ω)‖ ^ 2 + (n : ℝ)⁻¹ * ∑ j, ‖star X (e.unit i j Ω)‖ ^ 2) := by
  have hi (j : Fin n) : star (e.unit i i * X) (e.unit i j Ω) = star X (e.unit i j Ω) := by
    rw [star_mul, e.unit_star, mul_apply_eq_comp, ← mul_apply_eq_comp (e.unit i i),
      e.unit_mul, ite_eq_left rfl]
  have he := e.row_projection Ω i t X
  rw [rowObjective] at he
  simp only [hi, mul_apply_eq_comp] at he
  simp only [uniformObjective, hi, mul_apply_eq_comp, sub_left_inj]
  exact sub_left_inj.mp he

theorem uniform_total (Ω : H) (t : ℝ) (X : H →L[ℂ] H) :
    ∑ i, e.uniformObjective Ω i t (e.unit i i * X) =
      2 * (inner ℂ Ω (X Ω)).re -
      (t * ‖X Ω‖ ^ 2 + (n : ℝ)⁻¹ * ∑ i, ∑ j, ‖star X (e.unit i j Ω)‖ ^ 2) := by
  simp only [e.uniform_projection, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Complex.re_sum, ← sum_inner, ← sum_apply, e.sum_diag,
    one_apply_eq_self, e.projected_sq]

private theorem uniform_le_projection (i : Fin n) (ht : 0 < t) (X : H →L[ℂ] H) :
    e.uniformObjective Ω i t X ≤ e.uniformObjective Ω i t (e.unit i i * X) := by
  rw [e.uniform_projection, uniformObjective]
  exact sub_le_sub le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (e.projected_sq_le i _) ht.le) le_rfl)

private theorem row_assembly (Ω : H) (ht : 0 < t) (X : Fin n → ↥(join F P)) :
    ∃ Y : ↥(join F P), ∑ i, e.uniformObjective Ω i t (X i).val ≤
      ∑ i, e.uniformObjective Ω i t (e.unit i i * Y.val) := by
  let Y := ∑ i, e.unit i i * (X i).val
  have hy : Y ∈ join F P := sum_mem fun i _ =>
    mul_mem (le_join_left _ _ (e.unit_mem i i)) (X i).property
  have hi (i : Fin n) : e.unit i i * Y = e.unit i i * (X i).val := by
    unfold Y
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, e.unit_mul, ite_eq_left rfl]
    · intro j _ h
      rw [← mul_assoc, e.unit_mul, ite_eq_right (Ne.symm h), zero_mul]
    · simp
  refine ⟨⟨Y,hy⟩, Finset.sum_le_sum fun i _ => ?_⟩
  rw [hi]
  exact e.uniform_le_projection i ht _

theorem uniform_total_eq (Ω : H) (P : VonNeumannAlgebra H) (ht : 0 < t) :
    (⨆ X : ↥(join F P), ∑ i, e.uniformObjective Ω i t (e.unit i i * X.val)) =
      ∑ i, e.uniformRow Ω P i t := by
  let G (X : ↥(join F P)) := ∑ i, e.uniformObjective Ω i t (e.unit i i * X.val)
  have hu (X : ↥(join F P)) : G X ≤ ∑ i, e.uniformRow Ω P i t :=
    Finset.sum_le_sum fun i _ => e.uniformObjective_le i ht
      (mul_mem (le_join_left _ _ (e.unit_mem i i)) X.property)
  refine le_antisymm (ciSup_le hu) ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((n : ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx (i : Fin n) : ∃ X : ↥(join F P),
      e.uniformRow Ω P i t - δ < e.uniformObjective Ω i t X.val := by
    unfold uniformRow
    exact exists_lt_of_lt_ciSup (sub_lt_self _ hδ)
  choose X hX using hx
  obtain ⟨Y,hY⟩ := e.row_assembly Ω ht X
  have hb : BddAbove (Set.range G) := ⟨_, Set.forall_mem_range.mpr hu⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (sub_lt_iff_lt_add.mp (hX i)).le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  refine hs.trans (add_le_add (hY.trans (le_ciSup hb Y)) ?_)
  unfold δ
  field_simp
  linarith

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
