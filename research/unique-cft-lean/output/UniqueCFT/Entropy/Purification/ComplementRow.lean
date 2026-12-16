module

public import UniqueCFT.Entropy.Purification.Score
public import UniqueCFT.Entropy.WordRowResolvent

/-!
# Matrix rows in the commutant

A finite matrix row over the exterior algebra can be represented by
one rectangular intertwiner. Both the vacuum vector and the full
adjoint penalty are preserved under this representation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open Amplification Purification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F P : VonNeumannAlgebra H} {n : ℕ} (e : Chart F n)

/-- Rectangular operator with entries extracted from row `i`. -/
def exteriorRow (i : Fin n) (X : H →L[ℂ] H) : Space (Fin n) H →L[ℂ] H :=
  ∑ j, (e.coefficient X i j).comp (PiLp.proj 2 (fun _ : Fin n => H) j)

theorem exteriorRow_apply (i : Fin n) (X : H →L[ℂ] H) (u : Space (Fin n) H) :
    e.exteriorRow i X u = ∑ j, e.coefficient X i j (u j) := by
  rw [exteriorRow, sum_apply]
  rfl

theorem exteriorRow_mem (i : Fin n) {X : H →L[ℂ] H} (hX : X ∈ join F (cap P F)) :
    e.exteriorRow i X ∈ intertwiners (Fin n) (join F P) := by
  have hf : Factor F := ⟨n, Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt), ⟨e⟩⟩
  have hc : meet (join F (cap P F)) F.commutant = (join F P).commutant := by
    rw [join_comm F (cap P F), hf.closedOver (cap_apart P F), join_comm F P]
    rfl
  intro Y hY u
  rw [exteriorRow_apply, exteriorRow_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := e.coefficient_mem (le_join_left _ _) hX i j
  rw [hc] at h
  exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp h Y hY).symm (u j)

theorem exteriorRow_vector (i : Fin n) (X : H →L[ℂ] H) (Ω : H) :
    e.exteriorRow i X (e.rowVector Ω i) = (e.unit i i * X) Ω := by
  simp only [exteriorRow_apply, rowVector_apply, ← mul_apply_eq_comp, e.coefficient_unit,
    ← sum_apply, ← Finset.mul_sum, e.sum_diag, mul_one]

theorem exteriorRow_adjoint (i : Fin n) (X : H →L[ℂ] H) (Ω : H) (j : Fin n) :
    (e.exteriorRow i X).adjoint Ω j = star (e.coefficient X i j) Ω := by
  apply ext_inner_right ℂ
  intro v
  have h : inner ℂ ((e.exteriorRow i X).adjoint Ω) (put j v) =
      inner ℂ Ω (e.coefficient X i j v) := by
    rw [ContinuousLinearMap.adjoint_inner_left, e.exteriorRow_apply]
    rw [Finset.sum_eq_single j]
    · simp [put_apply]
    · intro k _ hk
      simp [put_apply, hk]
    · simp
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, ← h,
    PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [put_apply]
  · intro k _ hk
    simp [put_apply, hk]
  · simp

private theorem norm_unit_swap (j k : Fin n) (v : H) :
    ‖e.unit k j v‖ ^ 2 = ‖e.unit j j v‖ ^ 2 := by
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), ← expect_star_mul, e.unit_star,
    e.unit_mul]

/-- The squared norm of the amplified adjoint is exactly the reference
penalty, by transposing the two matrix-unit indices. -/
theorem exteriorRow_penalty (i : Fin n) (X : H →L[ℂ] H) (Ω : H) :
    ‖(e.exteriorRow i X).adjoint Ω‖ ^ 2 = ∑ j, ‖star X (e.unit i j Ω)‖ ^ 2 := by
  have h (j k : Fin n) : e.unit k k * star (e.coefficient X i j) =
      e.unit k j * star X * e.unit i k := by
    simpa only [star_mul, e.unit_star, mul_assoc] using
      congrArg star (e.coefficient_unit X k k i j)
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [exteriorRow_adjoint]
  calc
    _ = ∑ j, ∑ k, ‖e.unit k k (star (e.coefficient X i j) Ω)‖ ^ 2 := by
      simp only [e.projected_sq]
    _ = ∑ j, ∑ k, ‖e.unit j j (star X (e.unit i k Ω))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_apply_eq_comp, h, mul_apply_eq_comp, mul_apply_eq_comp, e.norm_unit_swap]
    _ = _ := by rw [Finset.sum_comm]; simp only [e.projected_sq]

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
