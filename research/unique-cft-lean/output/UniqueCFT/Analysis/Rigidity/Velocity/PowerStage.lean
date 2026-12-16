module

public import UniqueCFT.Analysis.Rigidity.Velocity.PowerAnchor
public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedExtension
import Mathlib.Tactic.Module

/-! Retain exactly the same normalization when a fixed number of
batches of extra points is appended. The constants are uniform over
all outer radii in a punctured interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set Metric Module
open scoped RealInnerProductSpace

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {r C T ε : ℝ} {x : E} {ι : Type u}

theorem fits_convex (x : E) : Convex ℝ {v | Fits r C T ε x v} := by
  intro u hu v hv a b ha hb hab
  have bound (p q : E) (z : ℝ) (hp : ‖p‖ ≤ z) (hq : ‖q‖ ≤ z) :
      ‖a • p+b • q‖ ≤ z := by
    apply (norm_add_le _ _).trans
    rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp ha)
      (mul_le_mul_of_nonneg_left hq hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  refine ⟨bound _ _ _ hu.1 hv.1,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have h := add_le_add (mul_le_mul_of_nonneg_left hu.2.1 ha)
      (mul_le_mul_of_nonneg_left hv.2.1 hb)
    rwa [← add_mul,hab,one_mul] at h
  intro h
  let w := (Real.log ‖x‖ / Real.log r) • x
  have he : a • u + b • v - w = a • (u-w)+b • (v-w) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  change ‖a • u + b • v - w‖ ≤ _
  rw [he]
  exact bound _ _ _ (hu.2.2 h) (hv.2.2 h)

theorem fits_closed (x : E) : IsClosed {v | Fits r C T ε x v} := by
  simp only [Fits,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (innerSL ℝ x).continuous).inter ?_)
  exact isClosed_iInter fun _ => isClosed_le (continuous_id.sub continuous_const).norm
    continuous_const

theorem matched_convex (p : ι → E) : Convex ℝ {V | Matched F r C T ε p V} := by
  intro V hV W hW a b ha hb hab
  constructor
  · intro i
    refine ⟨fits_convex _ (hV.1 i).1 (hW.1 i).1 ha hb hab,?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hV.1 i).2) (mul_nonneg hb (hW.1 i).2)
  intro i j
  simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub]
  exact fits_convex _ (hV.2 i j) (hW.2 i j) ha hb hab

variable [FiniteDimensional ℝ E]

theorem matched_compact (p : ι → E) : IsCompact {V | Matched F r C T ε p V} := by
  refine (isCompact_univ_pi (fun i => isCompact_closedBall (0:E) (C*‖p i‖))).of_isClosed_subset
    ?_ (fun V hV i _ => mem_closedBall_zero_iff.mpr (hV.1 i).1.1)
  simp only [Matched,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => IsClosed.inter ?_ ?_)
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  · change IsClosed ((fun V : ι → E => V i) ⁻¹' {v | Fits r C T ε (p i) v})
    exact (fits_closed (p i)).preimage (continuous_apply i)
  · exact isClosed_le continuous_const ((fderiv ℝ F (p i)).continuous.comp (continuous_apply i))
  change IsClosed ((fun V : ι → E => V j-V i) ⁻¹' {v | Fits r C T ε (p j-p i) v})
  exact (fits_closed (p j-p i)).preimage ((continuous_apply j).sub (continuous_apply i))

def matchedRule (F : E → ℝ) (r C T ε : ℝ) : Rule.{u} E where
  configs p := {V | Matched F r C T ε p V}
  restrict h e := ⟨fun i => h.1 (e i),fun i j => h.2 (e i) (e j)⟩
  convex := matched_convex
  compact := matched_compact

theorem matched_stage [Fintype ι] [Nontrivial E] (κ : Type u) [Fintype κ]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hT : 1 ≤ T) (hε : 0 < ε) (k : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R, ∀ p : ι → E,
      (∀ i, p i ∈ closedBall 0 (r/2)) →
      (stage κ (closedBall 0 (r/2)) (matchedRule F r C T ε) k p).Nonempty := by
  induction k generalizing ι with
  | zero => exact anchored hF hz hn hT hε
  | succ k ih =>
    obtain ⟨C,hC,R,hR,h⟩ := ih (ι := ι ⊕ (Fin (finrank ℝ (ι → E)+1) × κ))
    refine ⟨C,hC,R,hR,fun r hr => ?_⟩
    exact extend_stage (nonempty_closedBall.mpr (half_pos hr.1).le) (h r hr)

end UniqueCFT.Rigidity.Velocity.Power
end
