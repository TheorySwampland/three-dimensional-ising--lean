module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Detecting decay in a quotient

The observation may forget a closed space of perturbations. Pointwise
decay there becomes uniform on compact sets. Compactness of a single
step then controls the full orbit by one observed coordinate and a
strict contraction, without a choice of representatives of a quotient.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Set Filter Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] E} {q : E →L[ℝ] F}

theorem uniform_compact_zero {T : ℕ → E →L[ℝ] F} (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖T n x‖ < ε := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := T) fun x => by
    obtain ⟨c,hc⟩ := (h x).norm.bddAbove_range
    exact ⟨c,fun n => hc (mem_range_self n)⟩
  by_contra hn
  have hbad := frequently_atTop.mp (not_eventually.mp hn)
  push Not at hbad
  choose n hge x hmem hx using hbad
  obtain ⟨y,_,φ,hφ,hy⟩ := hK.tendsto_subseq hmem
  have ht := (tendsto_atTop_mono hge tendsto_id).comp hφ.tendsto_atTop
  have hu := (hy.sub (tendsto_const_nhds (x := y))).norm
  rw [sub_self,norm_zero] at hu
  have hv := (hu.const_mul C).add (((h y).comp ht).norm)
  rw [mul_zero,norm_zero,add_zero] at hv
  obtain ⟨j,hj⟩ := (hv.eventually_lt_const he).exists
  apply (not_lt_of_ge (hx (φ j)))
  refine lt_of_le_of_lt ?_ hj
  have hz := (T (n (φ j))).le_of_opNorm_le (hC _) (x (φ j) - y)
  rw [map_sub] at hz
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hz le_rfl)

theorem compact_defect (hA : IsCompactOperator A)
    (hq : ∀ x : E, q x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0)) :
    ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : E, ‖(A^m) x‖ ≤ ‖x‖/2 + C * ‖q (A x)‖ := by
  obtain ⟨K,hK,hI⟩ := hA.image_closedBall_subset_compact 1
  let S := q.ker
  have hc : IsClosed (S : Set E) := q.isClosed_ker
  let : CompleteSpace S := hc.completeSpace_coe
  have hk : IsCompact ((Subtype.val : S → E) ⁻¹' K) :=
    hc.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  obtain ⟨n,hn⟩ := (uniform_compact_zero
    (T := fun n : ℕ => (A^n).comp S.subtypeL)
    (fun x => hq x x.property) hk (by norm_num : (0:ℝ) < 1/2)).exists
  let L := K ∩ {y | 1/2 ≤ ‖(A^n) y‖}
  have hl : IsCompact L :=
    hK.inter_right (isClosed_le continuous_const (A^n).continuous.norm)
  have he : ∀ y ∈ L, 0 < ‖q y‖ := by
    intro y hy
    refine norm_pos_iff.mpr (fun hy' => ?_)
    exact (not_lt_of_ge hy.2) (hn ⟨y,hy'⟩ hy.1)
  have hu : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖(A^n) y‖ ≤ 1/2 + C * ‖q y‖ := by
    rcases L.eq_empty_or_nonempty with hl'|hl'
    · refine ⟨0,le_rfl,fun y hy => ?_⟩
      rw [zero_mul,add_zero]
      exact le_of_not_ge fun h => (show y ∉ L by rw [hl']; exact notMem_empty _) ⟨hy,h⟩
    have hd : ContinuousOn (fun y => ‖(A^n) y‖ / ‖q y‖) L :=
      (A^n).continuous.norm.continuousOn.div q.continuous.norm.continuousOn
        (fun y hy => (he y hy).ne')
    obtain ⟨u,hum,hu⟩ := hl.exists_isMaxOn hl' hd
    have hp := div_nonneg (norm_nonneg ((A^n) u)) (norm_nonneg (q u))
    refine ⟨_,hp,fun y hy => ?_⟩
    rcases le_total (‖(A^n) y‖) (1/2) with h|h
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg hp (norm_nonneg _)))
    have hy' : y ∈ L := ⟨hy,h⟩
    exact ((div_le_iff₀ (he y hy')).mp (hu hy')).trans (le_add_of_nonneg_left (by norm_num))
  obtain ⟨C,hC,hb⟩ := hu
  refine ⟨n+1,Nat.succ_pos _,C,hC,fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have hx' := norm_pos_iff.mpr hx
  have hm : ‖x‖⁻¹ • x ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx'.ne']
  have hh := hb _ (hI (mem_image_of_mem A hm))
  rw [map_smul,map_smul,map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at hh
  rw [pow_succ,mul_apply_eq_comp]
  field_simp at hh
  linarith only [hh]

end UniqueCFT.Scaling
end
