module

public import UniqueCFT.Analysis.Rigidity.Velocity.RefineShape
public import UniqueCFT.Analysis.Rigidity.Velocity.Separation
public import UniqueCFT.Analysis.Rigidity.Chain.Relax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The path needs only a weighted work bound. It is enough to find
one set of pointwise feasible velocities for each choice of weights,
even if the individual edge bounds are violated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Path

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {F : E → ℝ} {C : ℝ} {n : ℕ}

def energy (n : ℕ) (p : ℕ → ℝ) (x : ℕ → E) :=
  ∑ i ∈ range n,p i*‖x (i+1)-x i‖^2

def work (n : ℕ) (p : ℕ → ℝ) (x v : ℕ → E) :=
  ∑ i ∈ range n,p i*⟪x (i+1)-x i,v (i+1)-v i⟫

private def gap (n : ℕ) (x v : ℕ → E) (i : Fin n) :=
  -(‖x (i.val+1)-x i.val‖^2/4)-⟪x (i.val+1)-x i.val,v (i.val+1)-v i.val⟫

theorem mean_speed
    (ha : ∀ (n : ℕ) (x : ℕ → E), (∀ i ≤ n,x i ∈ S) → ∀ p : ℕ → ℝ,
      (∀ i,0 ≤ p i) → (∀ i,n ≤ i → p i = 0) →
      ∃ v : ℕ → E, (∀ i ≤ n,v i ∈ body F C (x i)) ∧ -(energy n p x/4) ≤ work n p x v) :
    Chain.MildSpeed S F C := by
  intro n x hx
  let K (i : ℕ) := if i ≤ n then body F C (x i) else {(0:E)}
  let U : Set (ℕ → E) := {v | ∀ i,v i ∈ K i}
  let A := gap n x '' U
  have hk (i) : Convex ℝ (K i) := by
    unfold K
    split
    · exact body_convex _ _ _
    exact convex_singleton _
  have ht (i) : IsCompact (K i) := by
    unfold K
    split
    · exact body_compact _ _ _
    exact isCompact_singleton
  have hc : Convex ℝ A := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb he
    refine ⟨a • u+b • v,fun i => hk i (hu i) (hv i) ha hb he,?_⟩
    funext i
    simp only [gap,Pi.add_apply,Pi.smul_apply,smul_eq_mul,inner_sub_right,inner_add_right,
      real_inner_smul_right]
    linarith only [congrArg (fun s => s*‖x (i.val+1)-x i.val‖^2) he]
  have hg : Continuous (gap n x) := by
    exact continuous_pi fun i => continuous_const.sub
      ((continuous_const (y := x (i.val+1)-x i.val)).inner (𝕜 := ℝ)
        ((continuous_apply (i.val+1)).sub (continuous_apply i.val)))
  have hb : IsCompact A := (isCompact_pi_infinite ht).image hg
  have he : ∃ z ∈ A,z ≤ 0 := by
    by_contra! hd
    obtain ⟨l,hl,hr⟩ := positive_separator hc hb hd
    let p i := if h : i < n then l ⟨i,h⟩ else 0
    have hp (i) : 0 ≤ p i := by
      unfold p
      split
      · exact hl _
      exact le_rfl
    obtain ⟨v,hv,hw⟩ := ha n x hx p hp (fun _ h => dite_eq_right (not_lt.mpr h))
    let w i := if i ≤ n then v i else 0
    have hu : w ∈ U := by
      intro i
      unfold w K
      split
      · exact hv i ‹_›
      exact rfl
    have hm := hr _ ⟨w,hu,rfl⟩
    have hgap : (∑ i,l i*gap n x w i) = -(energy n p x/4)-work n p x v := by
      unfold work energy
      rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,sum_div,
        ← sum_neg_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [gap,w,p,ite_eq_left i.isLt.le,ite_eq_left (show i.val+1 ≤ n from i.isLt),dite_eq_left i.isLt]
      ring
    rw [hgap] at hm
    exact hw.not_gt (sub_pos.mp hm)
  obtain ⟨_,⟨v,hv,rfl⟩,hgap⟩ := he
  refine ⟨fun i => -v i,fun i hi => ?_,fun i hi => ?_⟩
  · have hm : v i ∈ body F C (x i) := by simpa [K,hi] using hv i
    rw [norm_neg,inner_neg_right,map_neg]
    exact ⟨hm.1,by linarith only [hm.2.1,sq_nonneg ‖x i‖],neg_nonpos.mpr hm.2.2⟩
  rw [neg_sub_neg,← neg_sub (v (i+1)) (v i),inner_neg_right]
  have hq : -(‖x (i+1)-x i‖^2/4)-⟪x (i+1)-x i,v (i+1)-v i⟫ ≤ 0 := hgap ⟨i,hi⟩
  linarith only [hq]

end UniqueCFT.Rigidity.Velocity.Path
end
