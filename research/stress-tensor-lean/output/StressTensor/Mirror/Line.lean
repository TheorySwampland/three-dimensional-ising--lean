module

public import StressTensor.Mirror.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two outputs close to a common leading direction

No choice of singular vectors or linearity of scalar approximants is
needed. At a fixed outer ratio only two output vectors enter the fit.
A lower bound for the retained vector separates its leading coefficient
from zero. This yields a uniform contraction after removing that vector.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Common-line approximation of u and v for input norms m and n. -/
def PairApprox (u v : E) (m n M ε : ℝ) : Prop :=
  ∃ (w : E) (a b : ℝ), ‖w‖ ≤ 1 ∧ |a| ≤ M*m ∧
    ‖u - a • w‖ ≤ ε*m ∧ ‖v - b • w‖ ≤ ε*n

/-- One-step error after fitting the retained channel. -/
def fitRate (M α ε : ℝ) : ℝ := ε * (1 + M / (α - ε))

variable {u v : E} {m n M α ε : ℝ}

theorem PairApprox.fit (h : PairApprox u v m n M ε)
    (hn : 0 < n) (he : 0 ≤ ε) (ha : ε < α) (hv : α * n ≤ ‖v‖) :
    ∃ d : ℝ, ‖u - d • v‖ ≤ fitRate M α ε * m := by
  obtain ⟨w, a, b, hw, hm, hu, hb⟩ := h
  have hbn : (α - ε) * n ≤ |b| := by
    have h₀ : ‖v‖ ≤ ‖v - b • w‖ + |b| := calc
      _ = ‖(v - b • w) + b • w‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hw))
    rw [sub_mul]
    linarith only [hv, h₀, hb]
  have hdiff := sub_pos.mpr ha
  have hbp : 0 < |b| := (mul_pos hdiff hn).trans_le hbn
  have hbound : |a / b| * n ≤ M / (α - ε) * m := by
    rw [abs_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hbp hdiff]
    calc
      _ = |a| * ((α - ε) * n) := by ring
      _ ≤ _ := mul_le_mul hm hbn (mul_pos hdiff hn).le ((abs_nonneg _).trans hm)
  refine ⟨a/b, ?_⟩
  have heq : u - (a/b) • v = (u - a • w) - (a/b) • (v - b • w) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ (abs_pos.mp hbp)]
    abel
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine (add_le_add hu (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans ?_
  rw [mul_left_comm |a / b| ε n]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound he)).trans_eq
    (by unfold fitRate; ring)

/-- A testable version of the common-line condition for one block.
Neither the direction nor the coefficients have to agree across blocks. -/
def LineStep (P Y : ℝ → E) (t B M ε : ℝ) : Prop :=
  ∀ c : ℝ, PairApprox (P (B*t) - c • Y (B*t)) (Y (B*t)) ‖P t - c • Y t‖ ‖Y t‖ M ε

variable {P Y : ℝ → E} {t B : ℝ}

theorem LineStep.fit (h : LineStep P Y t B M ε)
    (hy : 0 < ‖Y t‖) (he : 0 ≤ ε) (ha : ε < α)
    (hret : α * ‖Y t‖ ≤ ‖Y (B*t)‖) {β : ℝ} (hrate : fitRate M α ε ≤ β)
    (c : ℝ) : ∃ d : ℝ, ‖P (B*t) - d • Y (B*t)‖ ≤ β * ‖P t - c • Y t‖ := by
  obtain ⟨d, hd⟩ := (h c).fit hy he ha hret
  refine ⟨c+d, ?_⟩
  rw [add_smul, ← sub_sub]
  exact hd.trans (mul_le_mul_of_nonneg_right hrate (norm_nonneg _))

end StressTensor.Mirror
end
