module

public import UniqueCFT.Entropy.Purification.ComplementRow

/-!
# Optimization over the complementary algebra

Every rectangular intertwiner is the exterior row of an admissible
operator. Projection to that row only improves the objective. This
identifies the two suprema without a faithfulness hypothesis.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open Amplification Purification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F P : VonNeumannAlgebra H} {n : ℕ} (e : Chart F n)

theorem exteriorRow_surjective (i : Fin n) {B : Space (Fin n) H →L[ℂ] H}
    (hB : B ∈ intertwiners (Fin n) (join F P)) :
    ∃ X ∈ join F (cap P F), e.exteriorRow i X = B := by
  let Y (j : Fin n) := B.comp (put j)
  have hy (j : Fin n) : Y j ∈ cap P F := by
    rw [cap, join_comm]
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA => ?_
    apply ContinuousLinearMap.ext
    intro x
    change A (B (put j x)) = B (put j (A x))
    rw [← hB A hA, diag_put]
  let X := ∑ j, e.unit i j * Y j
  have hX : X ∈ join F (cap P F) := sum_mem fun j _ =>
    mul_mem (le_join_left _ _ (e.unit_mem i j)) (le_join_right _ _ (hy j))
  have coeff (j : Fin n) : e.coefficient X i j = Y j := by
    have h (k : Fin n) : e.unit k i * X * e.unit j k = e.unit k k * Y j := by
      unfold X
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · have hh := VonNeumannAlgebra.mem_commutant_iff.mp (cap_apart P F (hy j))
          _ (e.unit_mem j k)
        rw [← mul_assoc, e.unit_mul, ite_eq_left rfl, mul_assoc, ← hh, ← mul_assoc,
          e.unit_mul, ite_eq_left rfl]
      · intro l _ hl
        have hh := VonNeumannAlgebra.mem_commutant_iff.mp (cap_apart P F (hy l))
          _ (e.unit_mem j k)
        rw [← mul_assoc, e.unit_mul, ite_eq_left rfl, mul_assoc, ← hh, ← mul_assoc,
          e.unit_mul, ite_eq_right hl, zero_mul]
      · simp
    simp only [coefficient, h, ← Finset.sum_mul, e.sum_diag, one_mul]
  refine ⟨X, hX, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  simp only [e.exteriorRow_apply, coeff, Y, ContinuousLinearMap.comp_apply, ← map_sum,
    ← decompose]

theorem exteriorRow_score (Ω : H) (i : Fin n) (t : ℝ) (X : H →L[ℂ] H) :
    2 * (inner ℂ (e.unit i i Ω) (e.exteriorRow i X (e.rowVector Ω i))).re -
      (t * ‖e.exteriorRow i X (e.rowVector Ω i)‖ ^ 2 +
        e.spectrum.weights Ω i * ‖(e.exteriorRow i X).adjoint Ω‖ ^ 2) =
      e.rowObjective Ω i t (e.unit i i * X) := by
  have h (j : Fin n) : star (e.unit i i * X) (e.unit i j Ω) = star X (e.unit i j Ω) := by
    rw [star_mul, e.unit_star, mul_apply_eq_comp, ← mul_apply_eq_comp (e.unit i i),
      e.unit_mul, ite_eq_left rfl]
  simp only [e.exteriorRow_vector, e.exteriorRow_penalty, rowObjective, h]

/-- The complementary row problem equals the dual problem of the
original join. Neither cyclicity nor commutation of `F` with `P` is needed. -/
theorem rowResolvent_dual (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    e.rowResolvent Ω (cap P F) i t = dualScore (join F P) Ω (e.rowVector Ω i)
      (e.unit i i Ω) t (e.spectrum.weights Ω i) := by
  let problem (B : ↥(intertwiners (Fin n) (join F P))) :=
    2 * (inner ℂ (e.unit i i Ω) (B.val (e.rowVector Ω i))).re -
      (t * ‖B.val (e.rowVector Ω i)‖ ^ 2 + e.spectrum.weights Ω i * ‖B.val.adjoint Ω‖ ^ 2)
  have hle (B : ↥(intertwiners (Fin n) (join F P))) :
      problem B ≤ e.rowResolvent Ω (cap P F) i t := by
    obtain ⟨X, hX, he⟩ := e.exteriorRow_surjective i B.property
    unfold problem
    rw [← he, e.exteriorRow_score]
    exact e.rowObjective_le i ht (mul_mem (le_join_left _ _ (e.unit_mem i i)) hX)
  change _ = ⨆ B, problem B
  refine le_antisymm (ciSup_le fun X => ?_) (ciSup_le hle)
  let B : ↥(intertwiners (Fin n) (join F P)) :=
    ⟨_, e.exteriorRow_mem i X.property⟩
  have hb : BddAbove (Set.range problem) :=
    ⟨_, Set.forall_mem_range.mpr hle⟩
  refine (e.le_projection i ht X.val).trans (le_trans ?_ (le_ciSup hb B))
  exact (e.exteriorRow_score Ω i t X.val).symm.le

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
