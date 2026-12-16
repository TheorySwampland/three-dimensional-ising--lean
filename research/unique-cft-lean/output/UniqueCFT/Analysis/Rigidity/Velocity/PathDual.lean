module

public import UniqueCFT.Analysis.Rigidity.Velocity.Separation
public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedWork
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! A path selection criterion with arbitrary edge radii. Separate
the compact product of permissible edge differences from the image
of the vertex bodies, then use the ordered divergence of the
separating vector as a balanced charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Path

open Metric Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {K : ℕ → Set E} {R : ℕ → ℝ}

private def vertices (K : ℕ → Set E) (n : ℕ) :=
  {V : ℕ → E | ∀ i, V i ∈ if i ≤ n then K i else {(0:E)}}

private def delta (n : ℕ) (V : ℕ → E) := fun i : Fin n => V i.val - V (i.val+1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem delta_compact (hk : ∀ i ≤ n, IsCompact (K i)) :
    IsCompact (delta n '' vertices K n) := by
  have h : IsCompact (vertices K n) := by
    refine isCompact_pi_infinite fun i => ?_
    by_cases hi : i ≤ n
    · rw [ite_eq_left hi]
      exact hk i hi
    rw [ite_eq_right hi]
    exact isCompact_singleton
  exact h.image (continuous_pi fun i => (continuous_apply _).sub (continuous_apply _))

omit [FiniteDimensional ℝ E] in
private theorem delta_convex (hc : ∀ i ≤ n, Convex ℝ (K i)) :
    Convex ℝ (delta n '' vertices K n) := by
  rintro _ ⟨V,hv,rfl⟩ _ ⟨W,hw,rfl⟩ a b ha hb hab
  refine ⟨a • V+b • W,fun i => ?_,?_⟩
  · have h : Convex ℝ (if i ≤ n then K i else {(0:E)}) := by
      split
      · exact hc _ ‹_›
      exact convex_singleton _
    exact h (hv i) (hw i) ha hb hab
  funext i
  simp only [delta,Pi.add_apply,Pi.smul_apply,smul_sub]
  abel

private def links (E : Type*) [NormedAddCommGroup E] (R : ℕ → ℝ) (n : ℕ) :=
  {q : Fin n → E | ∀ i, q i ∈ closedBall 0 (R i.val)}

private theorem exposed (L : (Fin n → E) →L[ℝ] ℝ) (hR : ∀ i < n, 0 ≤ R i) :
    ∃ q : Fin n → E, (∀ V : ℕ → E,
      L (delta n V) = ∑ i, ⟪q i, V i.val - V (i.val+1)⟫) ∧
    ∃ b ∈ links E R n, L b = ∑ i, R i.val * ‖q i‖ := by
  let T := fun i => L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => E) i)
  let q := fun i => (InnerProductSpace.toDual ℝ E).symm (T i)
  have he (U : Fin n → E) : L U = ∑ i, ⟪q i,U i⟫ := by
    simp only [q,InnerProductSpace.toDual_symm_apply]
    exact (L.sum_comp_single ℝ (fun _ : Fin n => E) U).symm
  refine ⟨q,fun V => he (delta n V),fun i => (R i.val / ‖q i‖) • q i,?_,?_⟩
  · intro i
    rw [mem_closedBall_zero_iff,norm_smul_of_nonneg (div_nonneg (hR _ i.isLt) (norm_nonneg _))]
    by_cases hz : q i = 0
    · simpa [hz] using hR _ i.isLt
    exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)).le
  rw [he]
  refine sum_congr rfl fun i _ => ?_
  by_cases hz : q i = 0
  · simp [hz]
  rw [real_inner_smul_self_right,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

theorem separate (hk : ∀ i ≤ n, IsCompact (K i)) (hc : ∀ i ≤ n, Convex ℝ (K i))
    (hR : ∀ i < n, 0 ≤ R i)
    (h : ∀ q : Fin n → E, ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ K i) ∧
      (∑ i, ⟪q i, V i.val - V (i.val+1)⟫) ≤ ∑ i, R i.val * ‖q i‖) :
    ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ K i) ∧ ∀ i < n, ‖V (i+1)-V i‖ ≤ R i := by
  have hne : ¬ Disjoint (links E R n) (delta n '' vertices K n) := by
    intro hd
    have h₁ : Convex ℝ (links E R n) :=
      fun _ hv _ hw _ _ ha hb hab i => convex_closedBall (0:E) _ (hv i) (hw i) ha hb hab
    have h₂ : IsClosed (links E R n) :=
      (isCompact_pi_infinite (fun i : Fin n => isCompact_closedBall (0:E) (R i.val))).isClosed
    obtain ⟨L,s,t,hb,ht,ha⟩ :=
      geometric_hahn_banach_closed_compact h₁ h₂ (delta_convex hc) (delta_compact hk) hd
    obtain ⟨q,hq,b,hb',he⟩ := exposed L hR
    obtain ⟨V,hV,hu⟩ := h q
    let W i := if i ≤ n then V i else 0
    have hw : W ∈ vertices K n := by
      intro i
      unfold W
      split
      · exact hV _ ‹_›
      exact rfl
    have hd' : delta n W = delta n V := by
      funext i
      simp only [delta,W,ite_eq_left i.isLt.le,ite_eq_left (show i.val+1 ≤ n from i.isLt)]
    have hx := (hb _ hb').trans (ht.trans (ha _ ⟨W,hw,hd'⟩))
    rw [he,hq] at hx
    exact hu.not_gt hx
  obtain ⟨_,hb,V,hv,rfl⟩ := Set.not_disjoint_iff.mp hne
  refine ⟨V,fun i hi => ?_,fun i hi => ?_⟩
  · simpa only [ite_eq_left hi] using hv i
  rw [norm_sub_rev]
  exact mem_closedBall_zero_iff.mp (hb ⟨i,hi⟩)

end UniqueCFT.Rigidity.Velocity.Path
end
