module

public import UniqueCFT.Entropy.Kosaki.Extraction
public import UniqueCFT.Entropy.Kosaki.WeakPairing
import Mathlib.Tactic.Positivity

/-! Weak subsequences for test operators on different Hilbert spaces.
Compress along contractive comparison maps, then recover every pair
of strongly approximating vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap TopologicalSpace
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    {J : ∀ n, E →L[ℝ] H n} {X : ∀ n, H n →L[ℝ] H n} {M : ℝ}

/-- Strong convergence with respect to comparison maps out of the
limiting Hilbert space. -/
def StrongApproximation (J : ∀ n, E →L[ℝ] H n) (u : ∀ n, H n) (a : E) : Prop :=
  Tendsto (fun n => ‖u n - J n a‖) atTop (𝓝 0)

theorem StrongApproximation.self (J : ∀ n, E →L[ℝ] H n) (a : E) :
    StrongApproximation J (fun n => J n a) a := by
  simp [StrongApproximation]

private theorem approx_le (hJ : ∀ n, ‖J n‖ ≤ 1) (n : ℕ) (a : E) : ‖J n a‖ ≤ ‖a‖ :=
  ((J n).le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg _) (hJ n))

private theorem pairing_error (hJ : ∀ n, ‖J n‖ ≤ 1) (hX : ∀ n, ‖X n‖ ≤ M)
    (n : ℕ) (u v : H n) (a b : E) :
    |⟪u, X n v⟫ - ⟪J n a, X n (J n b)⟫| ≤
      ‖u - J n a‖ * (M * (‖v - J n b‖ + ‖b‖)) + ‖a‖ * (M * ‖v - J n b‖) := by
  have hM := (norm_nonneg _).trans (hX n)
  have hv : ‖v‖ ≤ ‖v - J n b‖ + ‖b‖ :=
    (norm_le_norm_sub_add v (J n b)).trans (add_le_add le_rfl (approx_le hJ n b))
  have he : ⟪u, X n v⟫ - ⟪J n a, X n (J n b)⟫ =
      ⟪u - J n a, X n v⟫ + ⟪J n a, X n (v - J n b)⟫ := by
    rw [inner_sub_left, map_sub, inner_sub_right, sub_add_sub_cancel]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((X n).le_opNorm v).trans (mul_le_mul (hX n) hv (norm_nonneg _) hM))
      (norm_nonneg _))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (approx_le hJ n a)
      (((X n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hX n) (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _))

theorem tendsto_pair_on_approximants (hJ : ∀ n, ‖J n‖ ≤ 1) (hX : ∀ n, ‖X n‖ ≤ M)
    {u v : ∀ n, H n} {a b : E} {r : ℝ}
    (hu : StrongApproximation J u a) (hv : StrongApproximation J v b)
    (hr : Tendsto (fun n => ⟪J n a, X n (J n b)⟫) atTop (𝓝 r)) :
    Tendsto (fun n => ⟪u n, X n (v n)⟫) atTop (𝓝 r) := by
  unfold StrongApproximation at hu hv
  apply tendsto_of_tendsto_of_dist hr
  have hlim := (hu.mul ((hv.add_const ‖b‖).const_mul M)).add ((hv.const_mul M).const_mul ‖a‖)
  simp only [zero_mul, mul_zero, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
  rw [dist_comm, Real.dist_eq]
  exact pairing_error hJ hX n (u n) (v n) a b

theorem StrongApproximation.pair (hJ : ∀ n, ‖J n‖ ≤ 1)
    (hiso : ∀ a b, Tendsto (fun n => ⟪J n a, J n b⟫) atTop (𝓝 ⟪a, b⟫))
    (u v : ∀ n, H n) (a b : E) (hu : StrongApproximation J u a) (hv : StrongApproximation J v b) :
    Tendsto (fun n => ⟪u n, v n⟫) atTop (𝓝 ⟪a, b⟫) :=
  tendsto_pair_on_approximants (X := fun n => ContinuousLinearMap.id ℝ (H n))
    hJ (M := 1) (fun _ => norm_id_le) hu hv (hiso a b)

variable [SeparableSpace E] [CompleteSpace E] [∀ n, CompleteSpace (H n)]

/-- The weak limit exists after extraction even if the finite spaces
have unbounded dimension. Separability is needed only for the limit. -/
theorem extract_weak_pairing (hJ : ∀ n, ‖J n‖ ≤ 1) (hX : ∀ n, ‖X n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (x : E →L[ℝ] E), StrictMono φ ∧ ‖x‖ ≤ M ∧
      WeakPairing (StrongApproximation (fun n => J (φ n))) (fun n => X (φ n)) x := by
  let T (n : ℕ) := (adjoint (J n)).comp ((X n).comp (J n))
  have hb (n : ℕ) : ‖T n‖ ≤ M := by
    unfold T
    refine ((adjoint (J n)).opNorm_comp_le _).trans ?_
    rw [adjoint.norm_map]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hJ n)).trans ?_
    exact ((X n).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hJ n)).trans (hX n))
  obtain ⟨φ, x, hφ, hx, h⟩ := exists_weak_subsequence hb
  refine ⟨φ, x, hφ, hx, ⟨M, fun n => hX (φ n)⟩, ?_⟩
  intro u v a b hu hv
  apply tendsto_pair_on_approximants (J := fun n => J (φ n)) (X := fun n => X (φ n))
    (fun n => hJ (φ n)) (fun n => hX (φ n)) hu hv
  simpa only [T, ContinuousLinearMap.comp_apply, adjoint_inner_right] using h a b

end UniqueCFT.Entropy.Kosaki
end
