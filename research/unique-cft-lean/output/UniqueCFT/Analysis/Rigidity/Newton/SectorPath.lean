module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A short path can end either at the central face or at a
vanishing track. The same speed constant works for every smaller
positive exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector.Data

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] {v : E × (ℝ × ℝ) → ℝ}
    {a y : E} {i : Sector} {C r u β : ℝ}

theorem radial_escape (p : Data i v a) (hc : p.C ≤ C) (hd : 40*p.K^2*p.D ≤ C)
    (hy : ‖y‖ < p.R) (hr : r ∈ Icc (0:ℝ) p.R) (hu : u ∈ Icc (-1:ℝ) 1)
    (hs : r ≤ p.D*v (a+y,i.point r u)^β)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖drift p.regular i s y y r u - drift p.regular i t y y r u‖ ≤ 40*p.K^2*r*|s-t|) :
    Escape (centered a v) y (i.point r u) r C β := by
  have hp (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : 1-s ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  refine ⟨fun t => drift p.regular i (1-t) y y r u,?_,?_,?_,?_⟩
  · simp only [sub_zero,drift_one]
  · change v (a+y,drift p.regular i (1-1) y y r u) = 0
    rw [drift_zero p.regular i (show (1-1)*r = 0 by rw [sub_self,zero_mul])]
    exact p.zero _ hy
  · intro t ht
    refine ⟨?_,(p.drift_height hy hy hr hu (hp t ht)).trans
      (mul_le_mul_of_nonneg_right hc (p.nonneg _))⟩
    rw [drift_norm p.regular i hy hy hr hu (hp t ht)]
    exact mul_le_of_le_one_left hr.1 (hp t ht).2
  intro s hs' t ht
  have he := hf _ (hp s hs') _ (hp t ht)
  rw [show 1-s-(1-t) = t-s by ring,abs_sub_comm] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 40*p.K^2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (p.nonneg _) _)

theorem escape_of_speed (p : Data i v a) (hc : p.C ≤ C) (hd : 40*p.K^2*p.D ≤ C)
    (hy : ‖y‖ < p.R) (hr : r ∈ Icc (0:ℝ) p.R) (hu : u ∈ Icc (-1:ℝ) 1)
    (hb : β ∈ Ioc (0:ℝ) p.α)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖drift p.regular i s y y r u - drift p.regular i t y y r u‖ ≤ 40*p.K^2*r*|s-t|) :
    Escape (centered a v) y (i.point r u) r C β := by
  have he := fun hs => p.radial_escape hc hd hy hr hu (β := β) hs hf
  have hv := p.nonneg (a+y,i.point r u)
  have hD := zero_le_one.trans p.cost
  rcases hr.1.eq_or_lt with hr'|hr'
  · exact he (hr'.symm.trans_le (mul_nonneg hD (Real.rpow_nonneg hv β)))
  rcases le_total 1 (v (a+y,i.point r u)) with hl|hl
  · exact he ((hr.2.trans p.radius).trans (one_le_mul_of_one_le_of_one_le p.cost
      (Real.one_le_rpow hl hb.1.le)))
  have ht := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' hv hl hb.1.le hb.2) hD
  rcases p.short _ hy _ ⟨hr',hr.2⟩ _ hu with hg|⟨b,hb,hz,hs,hl⟩
  · exact he (hg.trans ht)
  have hk : 1 ≤ p.K^2 := one_le_pow₀ p.regular.one
  have hm : p.D ≤ C :=
    (le_mul_of_one_le_left hD (by linarith only [hk] : 1 ≤ 40*p.K^2)).trans hd
  have hw := p.regular.bound b hb (a+y) (by simpa [mem_ball] using hy) r ⟨hr',hr.2⟩
  exact p.angular_escape hc hm hy ⟨hr',hr.2⟩ hu hw hz (hs.trans ht) hl

end UniqueCFT.Rigidity.Newton.Sector.Data
end
