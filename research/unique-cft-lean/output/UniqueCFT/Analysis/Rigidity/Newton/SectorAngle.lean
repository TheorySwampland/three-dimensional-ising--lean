module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At short angular distance from a vanishing track, move on a
straight segment within the same side of the transverse square.
Every comparison distance stays within its prescribed factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector.Data

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] {v : E × (ℝ × ℝ) → ℝ}
    {a y : E} {i : Sector} {C r u w β : ℝ}

theorem angular_escape (p : Data i v a) (hc : p.C ≤ C) (hd : p.D ≤ C)
    (hy : ‖y‖ < p.R) (hr : r ∈ Ioc (0:ℝ) p.R) (hu : u ∈ Icc (-1:ℝ) 1)
    (hw : w ∈ Icc (-1:ℝ) 1) (hz : v (a+y,i.point r w) = 0)
    (hs : |u-w| ≤ p.D*v (a+y,i.point r u)^β)
    (hl : ∀ b ∈ p.B, |u-w| ≤ p.D*|u-b (a+y,r)|) :
    Escape (centered a v) y (i.point r u) r C β := by
  let g (t : ℝ) := (1-t)*u + t*w
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g t ∈ Icc (-1:ℝ) 1 := by
    have h₀ := sub_nonneg.mpr ht.2
    unfold g
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hu.1 h₀,mul_le_mul_of_nonneg_left hw.1 ht.1]
    linarith only [mul_le_mul_of_nonneg_left hu.2 h₀,mul_le_mul_of_nonneg_left hw.2 ht.1]
  refine ⟨fun t => i.point r (g t),by simp [g],by simpa [centered,g] using hz,?_,?_⟩
  · intro t ht
    refine ⟨(i.point_norm hr.1.le (hg t ht)).le,?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (p.nonneg _))
    apply p.compare y hy r hr u hu y hy r ⟨hr.1,le_rfl⟩ _ (hg t ht)
    intro b hb
    have hi : |g t-u| ≤ |u-w| := by
      rw [show g t-u = t*(w-u) by unfold g; ring,abs_mul,abs_of_nonneg ht.1,
        abs_sub_comm w u]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    refine (abs_sub_le _ u _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    linarith only [hi,hl b hb]
  intro s _ t _
  rw [i.point_angle hr.1.le,show g s - g t = (s-t)*(w-u) by unfold g; ring,
    abs_mul,abs_sub_comm w u]
  refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (hr.2.trans p.radius)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right hd
    (Real.rpow_nonneg (p.nonneg _) _))) (abs_nonneg _)

end UniqueCFT.Rigidity.Newton.Sector.Data
end
