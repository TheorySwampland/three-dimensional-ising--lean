module

public import UniqueCFT.Analysis.Rigidity.Velocity.Separation
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separation on one node of the reverse tree. The separating
weights are nonnegative. The ball pays exactly its radius times
the norm of their vector sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : ℕ} {u : E} {ρ : ℝ} {g : Fin B → E} {a : Fin B → ℝ}

theorem separate (hr : 0 ≤ ρ)
    (h : ¬∃ w, ‖u-w‖ ≤ ρ ∧ ∀ i, 0 ≤ ⟪g i,w⟫+a i) :
    ∃ t : Fin B → ℝ, (∀ i, 0 ≤ t i) ∧
      (∑ i, t i*(⟪g i,u⟫+a i)) + ρ*‖∑ i, t i • g i‖ < 0 := by
  let φ (w : E) (i : Fin B) := -(⟪g i,w⟫+a i)
  have hc : Continuous φ := continuous_pi fun i =>
    ((continuous_const.inner (𝕜 := ℝ) continuous_id).add continuous_const).neg
  have hs : Convex ℝ (φ '' closedBall u ρ) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ b c hb hc hbc
    refine ⟨_,convex_closedBall u ρ hx hy hb hc hbc,?_⟩
    funext i
    simp only [φ,inner_add_right,real_inner_smul_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [congrArg (fun r => r*a i) hbc]
  have hh : ∀ z ∈ φ '' closedBall u ρ, ¬ z ≤ 0 := by
    rintro _ ⟨w,hw,rfl⟩ hz
    refine h ⟨w,?_,fun i => neg_nonpos.mp (hz i)⟩
    rw [norm_sub_rev,← dist_eq_norm]
    exact mem_closedBall.mp hw
  obtain ⟨t,ht,he⟩ := positive_separator hs ((isCompact_closedBall _ _).image hc) hh
  let v : E := ∑ i, t i • g i
  let d := (ρ/‖v‖) • v
  have hd : ‖d‖ ≤ ρ := by
    by_cases hz : v = 0
    · simpa only [d,hz,smul_zero,norm_zero] using hr
    rw [show d = (ρ/‖v‖) • v from rfl,norm_smul_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  have hv : ⟪v,d⟫ = ρ*‖v‖ := by
    by_cases hz : v = 0
    · simp [hz]
    rw [show d = (ρ/‖v‖) • v from rfl,real_inner_smul_self_right,← mul_assoc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  have hu : u+d ∈ closedBall u ρ := by
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have ht' := he _ (mem_image_of_mem φ hu)
  refine ⟨t,ht,?_⟩
  change _ + ρ*‖v‖ < 0
  rw [← hv,show v = ∑ i, t i • g i from rfl,sum_inner,← sum_add_distrib]
  have hsum : (∑ i, (t i*(⟪g i,u⟫+a i)+⟪t i • g i,d⟫)) = -∑ i, t i*φ (u+d) i := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold φ
    rw [inner_add_right,real_inner_smul_left]
    ring
  rw [hsum]
  exact neg_neg_of_pos ht'

end UniqueCFT.Rigidity.Velocity.Grove
end
