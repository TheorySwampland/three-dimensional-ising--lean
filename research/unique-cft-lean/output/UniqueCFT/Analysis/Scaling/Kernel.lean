module

public import UniqueCFT.Analysis.Scaling.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A dense collection of decaying instrument changes

The constant in the geometric estimate can depend on the chosen
representative. Compactness supplies a common constant on one finite
net after a single step. The resulting estimate holds on the entire
closed space of invisible perturbations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Set Filter Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] E} {q : E →L[ℝ] F}
    {ρ : ℝ}

def geometric (A : E →L[ℝ] E) (ρ : ℝ) : Set E :=
  {x | ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖(A^n) x‖ ≤ ρ^n * K}

private theorem cover_kernel (hA : IsCompactOperator A) (hp : 0 ≤ ρ)
    (hq : ∀ x : E, q x = 0 → q (A x) = 0)
    (hd : ∀ x : E, q x = 0 → x ∈ closure (geometric A ρ ∩ q.ker)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖x‖ ≤ 1 → q x = 0 →
      ∃ y : E, q y = 0 ∧ ‖A x - y‖ ≤ 1/4 ∧ ∀ n : ℕ, ‖(A^n) y‖ ≤ ρ^n * B := by
  classical
  obtain ⟨K,hK,hi⟩ := hA.image_closedBall_subset_compact 1
  let L := K ∩ (q.ker : Set E)
  have hl : IsCompact L := hK.inter_right q.isClosed_ker
  have hx : ∀ x ∈ L, ∃ y : E, ∃ b : ℝ, 0 ≤ b ∧ q y = 0 ∧ dist x y < 1/8 ∧
      ∀ n : ℕ, ‖(A^n) y‖ ≤ ρ^n * b := by
    intro x hx
    obtain ⟨y,⟨⟨b,hb,ht⟩,hy⟩,he⟩ := Metric.mem_closure_iff.mp (hd x hx.2) (1/8) (by norm_num)
    exact ⟨y,b,hb,hy,he,ht⟩
  choose! y b hb hy hxy hstep using hx
  obtain ⟨s,hs,hu⟩ := hl.elim_nhds_subcover (fun z => ball z (1/8))
    (fun _ _ => ball_mem_nhds _ (by norm_num))
  have hn : 0 ≤ ∑ z ∈ s, b z := Finset.sum_nonneg fun _ hz => hb _ (hs _ hz)
  refine ⟨_,hn,fun x hx hx' => ?_⟩
  have hm : A x ∈ L := ⟨hi (Set.mem_image_of_mem A
    (by rw [mem_closedBall,dist_zero_right]; exact hx)),hq x hx'⟩
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hu hm)
  have hz' := hs z hz
  refine ⟨y z,hy z hz',?_,fun n => (hstep z hz' n).trans
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun i hi => hb i (hs _ hi)) hz) (pow_nonneg hp _))⟩
  rw [← dist_eq_norm]
  exact (dist_triangle (A x) z (y z)).trans (by
    linarith only [(show dist (A x) z < 1/8 from h),hxy z hz'])

theorem kernel_bound (hA : IsCompactOperator A) (hp : 0 ≤ ρ) (hr : ρ < 1)
    (hq : ∀ x : E, q x = 0 → q (A x) = 0)
    (hd : ∀ x : E, q x = 0 → x ∈ closure (geometric A ρ ∩ q.ker)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (x : E), q x = 0 →
      ‖(A^n) x‖ ≤ ((1+ρ)/2)^n * M * ‖x‖ := by
  obtain ⟨B,hB,h⟩ := cover_kernel hA hp hq hd
  let M := 1+4*B
  let t := (1+ρ)/2
  have hM : 0 < M := by unfold M; positivity
  have ht : 0 < t := by unfold t; positivity
  have hρ : ρ ≤ t := by unfold t; linarith only [hr]
  refine ⟨M,hM,fun n => ?_⟩
  induction n with
  | zero =>
    intro x _
    rw [pow_zero,pow_zero,one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (by unfold M; linarith)
  | succ n ih =>
    have hu (x : E) (hx : ‖x‖ ≤ 1) (hx' : q x = 0) :
        ‖(A^(n+1)) x‖ ≤ t^(n+1)*M := by
      obtain ⟨y,hy,hd',hb⟩ := h x hx hx'
      have hj := ih (A x - y) (by rw [map_sub,hq x hx',hy,sub_zero])
      have hj' : ‖(A^n) (A x-y)‖ ≤ t^n * M * (1/4) :=
        hj.trans (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ t^n*M))
      have hk := (hb n).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hρ n) hB)
      have hmid : M*(1/4) + B ≤ t*M := by
        have hv : 1/2 ≤ t := by unfold t; linarith only [hp]
        have hb' : M*(1/4) + B ≤ 1/2*M := by unfold M; linarith
        exact hb'.trans (mul_le_mul_of_nonneg_right hv hM.le)
      rw [pow_succ,mul_apply_eq_comp,pow_succ]
      rw [map_sub] at hj'
      exact (norm_le_norm_sub_add _ ((A^n) y)).trans
        ((add_le_add hj' hk).trans (by
          linarith only [mul_le_mul_of_nonneg_left hmid (pow_nonneg ht.le n)]))
    intro x hx
    rcases eq_or_ne x 0 with rfl|hh
    · simp
    have hp' := norm_pos_iff.mpr hh
    have hw := hu (‖x‖⁻¹ • x) (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp'.ne'])
      (by rw [map_smul,hx,smul_zero])
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div] at hw
    exact (div_le_iff₀ hp').mp hw

theorem kernel_decay (hA : IsCompactOperator A) (hp : 0 ≤ ρ) (hr : ρ < 1)
    (hq : ∀ x : E, q x = 0 → q (A x) = 0)
    (hd : ∀ x : E, q x = 0 → x ∈ closure (geometric A ρ ∩ q.ker)) :
    ∀ x : E, q x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := kernel_bound hA hp hr hq hd
  intro x hx
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (1+ρ)/2) (by linarith only [hr])
  exact squeeze_zero_norm (fun n => hm n x hx) (by
    simpa only [zero_mul] using (ht.mul_const M).mul_const ‖x‖)

end UniqueCFT.Scaling
end
