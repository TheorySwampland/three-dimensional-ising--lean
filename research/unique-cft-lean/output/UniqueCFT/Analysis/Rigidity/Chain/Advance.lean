module

public import UniqueCFT.Analysis.Rigidity.Chain.Velocity
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous extension by one positive time increment. The
number of vertices is finite, but their distances can be zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Speed

open Filter Set Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Reach (r : ℝ) (F : E → ℝ) (C : ℝ) (n : ℕ) (p : ℕ → E)
    (ε t : ℝ) (q : ℕ → E) : Prop where
  inside : ∀ i, q i ∈ closedBall (0:E) r
  size : ∀ i ≤ n, ‖q i‖^2 ≤ (1-t/2)*‖p i‖^2
  move : ∀ i ≤ n, ‖q i-p i‖ ≤ t*C*‖p i‖
  height : ∀ i ≤ n, F (q i) ≤ F (p i)+t*ε
  length : ∀ i < n, ‖q (i+1)-q i‖^2 ≤ (1-t/2)*‖p (i+1)-p i‖^2+t*ε

variable {r ε C t h : ℝ} {F : E → ℝ} {n : ℕ} {p q : ℕ → E}

omit [InnerProductSpace ℝ E] in
theorem size_le {x y : E} (ht : 0 ≤ t) (hy : ‖y‖^2 ≤ (1-t/2)*‖x‖^2) :
    ‖y‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hy,mul_nonneg ht (sq_nonneg ‖x‖)]

omit [InnerProductSpace ℝ E] in
theorem start (hp : ∀ i ≤ n, p i ∈ closedBall (0:E) r) :
    ∃ q, Reach r F C n p ε 0 q := by
  let q := fun i => if i ≤ n then p i else p 0
  have he (i : ℕ) (hi : i ≤ n) : q i = p i := ite_eq_left hi
  refine ⟨q,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ≤ n
    · rw [he _ hi]
      exact hp i hi
    simpa only [q,ite_eq_right hi] using hp 0 (Nat.zero_le _)
  · intro i hi
    simp [he i hi]
  · intro i hi
    simp [he i hi]
  · intro i hi
    simp [he i hi]
  intro i hi
  simp [he (i+1) hi,he i hi.le]

theorem advance (hs : Speed (closedBall (0:E) r) F C) (hc : 0 ≤ C)
    (hf : ∀ x ∈ closedBall (0:E) r, DifferentiableAt ℝ F x)
    (hp : ∀ i ≤ n, p i ∈ closedBall (0:E) r)
    (hε : 0 < ε) (ht : 0 ≤ t) (ht' : t < h) (hh : h ≤ 1) (hq : Reach r F C n p ε t q) :
    ∃ s ∈ Ioc t h, ∃ z, Reach r F C n p ε s z := by
  obtain ⟨V,hV,hD⟩ := hs n q (fun i _ => hq.inside i)
  let Z (s : ℝ) (i : ℕ) := q i+s • V i
  have ht₀ := ht'.trans_le hh
  have hr : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i ≤ n, ‖Z s i‖^2 ≤ (1-(t+s)/2)*‖p i‖^2 :=
    (eventually_all_finite (finite_Iic n)).mpr fun i hi =>
      radius ht₀ (hq.size i hi) (hV i hi).1 (hV i hi).2.1
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i ≤ n, F (Z s i) ≤ F (p i)+(t+s)*ε :=
    (eventually_all_finite (finite_Iic n)).mpr fun i hi =>
      value (hf _ (hq.inside i)) hε (hq.height i hi) (hV i hi).2.2
  have hd : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i < n,
      ‖Z s (i+1)-Z s i‖^2 ≤ (1-(t+s)/2)*‖p (i+1)-p i‖^2+(t+s)*ε := by
    apply (eventually_all_finite (finite_Iio n)).mpr
    intro i hi
    filter_upwards [edge ht₀ ht hε (hq.length i hi) (hD i hi)] with s hs'
    simpa only [Z,add_sub_add_comm,← smul_sub] using hs'
  obtain ⟨s,hs',hl,hr',hu',hd'⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from
    self_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr ht'))).and (hr.and (hu.and hd)))).exists
  let z := fun i => if i ≤ n then Z s i else q i
  have he (i : ℕ) (hi : i ≤ n) : z i = Z s i := ite_eq_left hi
  refine ⟨t+s,⟨lt_add_of_pos_right _ hs',by linarith only [show s < h-t from hl]⟩,
    z,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ≤ n
    · rw [he _ hi,mem_closedBall,dist_zero_right]
      exact (size_le (add_nonneg ht hs'.le) (hr' i hi)).trans
        (by simpa only [mem_closedBall,dist_zero_right] using hp i hi)
    simpa only [z,ite_eq_right hi] using hq.inside i
  · intro i hi
    rw [he i hi]
    exact hr' i hi
  · intro i hi
    rw [he i hi]
    have hv := (hV i hi).1.trans (mul_le_mul_of_nonneg_left (size_le ht (hq.size i hi)) hc)
    have hdist : ‖Z s i-q i‖ ≤ s*(C*‖p i‖) := by
      unfold Z
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs'.le]
      exact mul_le_mul_of_nonneg_left hv hs'.le
    linarith only [norm_sub_le_norm_sub_add_norm_sub (Z s i) (q i) (p i),hq.move i hi,hdist]
  · intro i hi
    rw [he i hi]
    exact hu' i hi
  intro i hi
  rw [he (i+1) hi,he i hi.le]
  exact hd' i hi

end UniqueCFT.Rigidity.Chain.Speed
end
