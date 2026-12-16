module

public import UniqueCFT.Analysis.Rigidity.Velocity.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Capping the displacement of a projection preserves firm
nonexpansion. Near the body the correction is exact, and a remote
point moves by at most the cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Body

open Set
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ L M m : ℝ} {x y u v : E}

def ratio (δ : ℝ) (r : E) := if ‖r‖ ≤ δ then 1 else δ / ‖r‖

def cap (δ : ℝ) (r : E) := ratio δ r • r

omit [InnerProductSpace ℝ E] in
theorem ratio_mem (hδ : 0 ≤ δ) (r : E) : ratio δ r ∈ Icc (0:ℝ) 1 := by
  by_cases h : ‖r‖ ≤ δ
  · rw [ratio,ite_eq_left h]
    exact ⟨zero_le_one,le_rfl⟩
  rw [ratio,ite_eq_right h]
  exact ⟨div_nonneg hδ (norm_nonneg _),(div_le_one (hδ.trans_lt (lt_of_not_ge h))).mpr
    (lt_of_not_ge h).le⟩

theorem cap_eq {r : E} (h : ‖r‖ ≤ δ) : cap δ r = r := by rw [cap,ratio,ite_eq_left h,one_smul]

theorem cap_norm (hδ : 0 ≤ δ) (r : E) : ‖cap δ r‖ = min ‖r‖ δ := by
  by_cases h : ‖r‖ ≤ δ
  · rw [cap_eq h,min_eq_left h]
  have hp := hδ.trans_lt (lt_of_not_ge h)
  rw [cap,norm_smul_of_nonneg (ratio_mem hδ r).1,ratio,ite_eq_right h,
    div_mul_cancel₀ _ hp.ne',min_eq_right (lt_of_not_ge h).le]

theorem cap_normal (hδ : 0 ≤ δ) (r : E) {s : E} (hs : ‖s‖ ≤ δ) :
    ⟪r-cap δ r,s-cap δ r⟫ ≤ 0 := by
  by_cases h : ‖r‖ ≤ δ
  · rw [cap_eq h,sub_self,inner_zero_left]
  have hp := hδ.trans_lt (lt_of_not_ge h)
  have he : ⟪r,cap δ r⟫ = ‖r‖*δ := by
    rw [cap,real_inner_smul_right,real_inner_self_eq_norm_sq,ratio,ite_eq_right h,
      sq,← mul_assoc,div_mul_cancel₀ _ hp.ne',mul_comm]
  have hb : ⟪r,s-cap δ r⟫ ≤ 0 := by
    rw [inner_sub_right,he]
    exact sub_nonpos.mpr ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _)))
  rw [show r-cap δ r = (1-ratio δ r) • r by rw [sub_smul,one_smul,cap],real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ratio_mem hδ r).2) hb

variable (B : Body E)

def clip (δ : ℝ) (v : E) := v-cap δ (v-B.project v)

theorem clip_shift (hδ : 0 ≤ δ) (u v : E) :
    ⟪B.clip δ v - B.clip δ u, cap δ (v-B.project v) - cap δ (u-B.project u)⟫ ≥ 0 := by
  let r := v-B.project v
  let s := u-B.project u
  have hp : ⟪B.project v-B.project u,cap δ r⟫ ≥ 0 := by
    rw [real_inner_comm,cap,real_inner_smul_left,← neg_sub (B.project u),
      inner_neg_right]
    exact mul_nonneg (ratio_mem hδ r).1 (neg_nonneg.mpr (B.normal v (B.mem u)))
  have hq : ⟪B.project v-B.project u,cap δ s⟫ ≤ 0 := by
    rw [real_inner_comm,cap,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (ratio_mem hδ s).1 (B.normal u (B.mem v))
  have hr := cap_normal hδ r ((cap_norm hδ s).trans_le (min_le_right _ _))
  have hs := cap_normal hδ s ((cap_norm hδ r).trans_le (min_le_right _ _))
  rw [← neg_sub (cap δ r) (cap δ s),inner_neg_right] at hr
  have he : B.clip δ v-B.clip δ u =
      (B.project v-B.project u) + ((r-cap δ r)-(s-cap δ s)) := by
    unfold clip r s
    module
  change 0 ≤ ⟪_,cap δ r-cap δ s⟫
  rw [he,inner_add_left,inner_sub_left (r-cap δ r),inner_sub_right (B.project v-B.project u)]
  linarith only [hp,hq,hr,hs]

theorem clip_nonexpansive (hδ : 0 ≤ δ) (u v : E) :
    ‖B.clip δ v-B.clip δ u‖ ≤ ‖v-u‖ := by
  have he : v-u = (B.clip δ v-B.clip δ u) +
      (cap δ (v-B.project v)-cap δ (u-B.project u)) := by unfold clip; module
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he,norm_add_sq_real]
  linarith only [B.clip_shift hδ u v,sq_nonneg (‖cap δ (v-B.project v)-cap δ (u-B.project u)‖)]

def clipped (M δ : ℝ) (x u : E) := M • x + B.clip δ (u-M • x)

theorem clipped_control (hδ : 0 ≤ δ) (M : ℝ) (x u : E) :
    ‖B.clipped M δ x u-u‖ ≤ δ := by
  let r := (u-M • x)-B.project (u-M • x)
  rw [show B.clipped M δ x u-u = -(cap δ r) by unfold clipped clip r; module,
    norm_neg,cap_norm hδ]
  exact min_le_right _ _

theorem clipped_eq (h : ‖B.adjust M x u-u‖ ≤ δ) :
    B.clipped M δ x u = B.adjust M x u := by
  rw [B.adjust_gap,norm_sub_rev] at h
  rw [clipped,clip,cap_eq h,sub_sub_cancel,adjust]

theorem clipped_increment (h : Increment L m x y u v) (hl : L ≤ M) (hδ : 0 ≤ δ) :
    Increment M m x y (B.clipped M δ x u) (B.clipped M δ y v) := by
  unfold Increment
  rw [clipped,clipped,add_sub_add_comm,← smul_sub,add_sub_cancel_left]
  apply (B.clip_nonexpansive hδ _ _).trans
  rw [sub_sub_sub_comm,← smul_sub]
  exact h.raise hl

end UniqueCFT.Rigidity.Velocity.Body
end
