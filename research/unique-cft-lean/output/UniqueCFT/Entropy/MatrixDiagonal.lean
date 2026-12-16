module

public import UniqueCFT.Entropy.MatrixWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A common strong-star choice on changing real Hilbert spaces

The finite observations need not be nested. Uniformly bounded recovery
on each finite set of comparison vectors suffices for one sequence
recovering the operator and its adjoint on all strongly moving inputs.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Topology TopologicalSpace ContinuousLinearMap

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : ∀ n, E →L[ℝ] H n} {Y : ∀ n, H n →L[ℝ] H n} {x : E →L[ℝ] E} {K : ℝ}

theorem StrongAction.of_dense_comparison (hJ : ∀ n, ‖J n‖ ≤ 1)
    {v : ℕ → E} (hv : DenseRange v) (hK : 0 ≤ K) (hb : ∀ n, ‖Y n‖ ≤ K)
    (ha : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      dist (Y n (J n (v i))) (J n (x (v i))) < ε) :
    StrongAction (StrongApproximation J) Y x := by
  apply StrongAction.of_comparison hb
  intro a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < K + ‖x‖ + 1 := by positivity
  obtain ⟨i,hi⟩ := hv.exists_dist_lt a (div_pos (half_pos hε) hp)
  have hi' := (lt_div_iff₀ hp).mp hi
  filter_upwards [ha i _ (half_pos hε)] with n hn
  have hc (u w : E) : dist (J n u) (J n w) ≤ dist u w :=
    ((J n).dist_le_opNorm _ _).trans (mul_le_of_le_one_left dist_nonneg (hJ n))
  have h₁ : dist (Y n (J n a)) (Y n (J n (v i))) ≤ K * dist a (v i) :=
    ((Y n).dist_le_opNorm _ _).trans (mul_le_mul (hb n) (hc _ _) dist_nonneg hK)
  have h₂ : dist (J n (x a)) (J n (x (v i))) ≤ ‖x‖ * dist a (v i) :=
    (hc _ _).trans (x.dist_le_opNorm _ _)
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm]
  refine (dist_triangle4_right _ _ (Y n (J n (v i))) (J n (x (v i)))).trans_lt ?_
  linarith only [hn,hi',h₁,h₂,dist_nonneg (x := a) (y := v i)]

variable [CompleteSpace E] [∀ n, CompleteSpace (H n)]

def WordNear (J : ∀ n, E →L[ℝ] H n) (n : ℕ) (x : E →L[ℝ] E) (Y : H n →L[ℝ] H n)
    (a : E) (ε : ℝ) : Prop :=
  dist (Y (J n a)) (J n (x a)) < ε ∧
  dist (adjoint Y (J n a)) (J n (adjoint x a)) < ε

theorem StrongAction.select [SeparableSpace E]
    {Z : ℕ → Type*} (action : ∀ n, Z n → H n →L[ℝ] H n) (ok : ∀ n, Z n → Prop)
    (hJ : ∀ n, ‖J n‖ ≤ 1) (hK : 0 ≤ K)
    (hi : ∀ n, ∃ z, ok n z ∧ ‖action n z‖ ≤ K)
    (h : ∀ D : Finset E, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ z, ok n z ∧
      ‖action n z‖ ≤ K ∧ ∀ a ∈ D, WordNear J n x (action n z) a ε) :
    ∃ y : ∀ n, Z n, (∀ n, ok n (y n)) ∧ (∀ n, ‖action n (y n)‖ ≤ K) ∧
      StrongAction (StrongApproximation J) (fun n => action n (y n)) x ∧
      StrongAction (StrongApproximation J) (fun n => adjoint (action n (y n))) (adjoint x) := by
  classical
  let v := denseSeq E
  let δ (m : ℕ) := 1 / ((m : ℝ) + 1)
  let good n m := ∃ z, ok n z ∧ ‖action n z‖ ≤ K ∧
    ∀ j < m, WordNear J n x (action n z) (v j) (δ m)
  have hg (m : ℕ) : ∀ᶠ n in atTop, good n m := by
    have hδ : 0 < δ m := by unfold δ; positivity
    filter_upwards [h ((Finset.range m).image v) _ hδ] with n hn
    obtain ⟨z,hz,hb,ha⟩ := hn
    exact ⟨z,hz,hb,fun j hj => ha _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))⟩
  have h₀ n : good n 0 := by
    obtain ⟨z,hz,hb⟩ := hi n
    exact ⟨z,hz,hb,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  let m n := Nat.findGreatest (good n) n
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop i,hg i] with n hn hni
    exact Nat.le_findGreatest hn hni
  have he n : good n (m n) := Nat.findGreatest_spec (Nat.zero_le _) (h₀ n)
  unfold good at he
  choose y hy hb ha using he
  have hd : Tendsto (fun n => δ (m n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  have hu i ε (hε : 0 < ε) : ∀ᶠ n in atTop, WordNear J n x (action n (y n)) (v i) ε := by
    filter_upwards [hm.eventually (eventually_gt_atTop i), hd.eventually_lt_const hε]
      with n hn hn'
    exact ⟨(ha n i hn).1.trans hn', (ha n i hn).2.trans hn'⟩
  refine ⟨y,hy,hb,of_dense_comparison hJ (denseRange_denseSeq E) hK hb ?_,
    of_dense_comparison hJ (denseRange_denseSeq E) hK
      (fun n => (adjoint.norm_map _).le.trans (hb n)) ?_⟩
  · exact fun i ε hε => (hu i ε hε).mono fun _ h => h.1
  · exact fun i ε hε => (hu i ε hε).mono fun _ h => h.2

end UniqueCFT.Entropy.Kosaki
end
