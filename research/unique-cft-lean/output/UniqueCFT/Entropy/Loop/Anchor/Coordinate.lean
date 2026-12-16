module

public import UniqueCFT.Entropy.Loop.Anchor.Common
public import UniqueCFT.Geometry.ArcMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinates at the moving contact. The location on the arc is
measured in the original shoulder frame and pulled back to the fixed
lattice frame by one rigid motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Geometry.CapGraph

variable (g : Bend) {z : ℂ} {r β : ℝ}

def base (r : ℝ) : ℂ := ⟨-(r*sin g.α),-(r*(1-cos g.α))⟩
def localAt (r : ℝ) (z : ℂ) := turn (-g.α) z + g.base r

theorem local_re (r : ℝ) (z : ℂ) :
    (g.localAt r z).re = cos g.α*z.re - sin g.α*z.im - r*sin g.α := by
  simp only [localAt,base,Complex.add_re,turn_re,cos_neg,sin_neg]
  ring

theorem local_im (r : ℝ) (z : ℂ) :
    (g.localAt r z).im = sin g.α*z.re + cos g.α*z.im - r*(1-cos g.α) := by
  simp only [localAt,base,Complex.add_im,turn_im,cos_neg,sin_neg]
  ring

theorem measurable_localAt (r : ℝ) : Measurable (g.localAt r) :=
  ((continuous_turn.comp (continuous_const.prodMk continuous_id)).add continuous_const).measurable

theorem local_rev (r : ℝ) (z : ℂ) : g.localAt (g.T-r) (g.rev z) = -g.localAt r z := by
  apply Complex.ext
  · simp only [local_re,Complex.neg_re,Layout.rev,g.span,g.rise]
    ring
  simp only [local_im,Complex.neg_im,Layout.rev,g.span,g.rise]
  linear_combination g.T * sin_sq_add_cos_sq g.α

theorem local_pivot (r : ℝ) (z : ℂ) :
    (g.localAt r z).re = (g.pivot z - r)*sin g.α := by
  rw [local_re,pivot,sub_mul,sub_mul,div_mul_cancel₀ _ g.sine.ne']
  ring

theorem local_dist (r : ℝ) (z : ℂ) :
    dist (g.localAt r z) (pole r) = dist z (pole r) := by
  have he : g.localAt r (pole r) = pole r := by
    apply Complex.ext <;> simp only [local_re,local_im,pole] <;> ring
  calc
    _ = dist (g.localAt r z) (g.localAt r (pole r)) := by rw [he]
    _ = _ := by
      rw [localAt,localAt,dist_add_right]
      exact (rotation (Circle.exp (- -g.α))).dist_map _ _

theorem zone_rev (hz : z ∈ g.zone) : g.rev z ∈ g.zone := by
  rcases hz with h|h
  · exact Or.inr (by rw [Layout.flip,mem_preimage,Layout.rev_rev]; exact h)
  exact Or.inl h

theorem zone_range (hz : z ∈ g.zone) :
    -6*g.d ≤ z.re ∧ z.re ≤ g.X+6*g.d ∧ |z.im| ≤ 2*g.d := by
  rw [abs_le]
  rcases hz with h|h
  · exact ⟨by linarith only [h.1,g.radius],h.2.1,by linarith only [h.2.2.1],
      by linarith only [h.2.2.2,g.radius]⟩
  have hx : -4*g.d ≤ g.X-z.re := h.1
  have hx' : g.X-z.re ≤ g.X+6*g.d := h.2.1
  have hy : -2*g.d < -g.Y-z.im := h.2.2.1
  have hy' : -g.Y-z.im < 0 := h.2.2.2
  exact ⟨by linarith only [hx'],by linarith only [hx,g.radius],
    by linarith only [hy',g.short,g.radius],by linarith only [hy,g.high]⟩

theorem local_min (hz : z ∈ g.zone) (r : ℝ) :
    -(r*sin g.α) - 8*g.d ≤ (g.localAt r z).re := by
  obtain ⟨hx,_,hy⟩ := g.zone_range hz
  have h₁ := mul_le_mul_of_nonneg_left hx g.cosine.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 g.sine.le
  rw [local_re]
  linarith only [h₁,h₂,mul_le_of_le_one_left g.radius.le (cos_le_one g.α),
    mul_le_of_le_one_left g.radius.le (sin_le_one g.α)]

theorem local_max (hz : z ∈ g.zone) (r : ℝ) :
    (g.localAt r z).re ≤ (g.T-r)*sin g.α + 8*g.d := by
  have he := g.local_min (g.zone_rev hz) (g.T-r)
  rw [local_rev,Complex.neg_re] at he
  linarith only [he]

theorem local_height (hz : z ∈ g.zone) (hr : r ∈ g.interval) :
    |(g.localAt r z).im| ≤ 10*g.d := by
  obtain ⟨hx,hx',hy⟩ := g.zone_range hz
  have h₀ : g.T*sin g.α^2 ≤ 2*g.Y := by
    have he : sin g.α^2 ≤ 2*(1-cos g.α) := by
      linarith only [sin_sq_add_cos_sq g.α,sq_nonneg (1-cos g.α)]
    linarith only [mul_le_mul_of_nonneg_left he g.total.le,g.rise]
  have h₁ : |sin g.α*z.re| ≤ 2*g.Y+6*g.d := by
    rw [abs_mul,abs_of_pos g.sine]
    have he : |z.re| ≤ g.X+6*g.d := abs_le.mpr
      ⟨by linarith only [hx,g.wide],hx'⟩
    apply (mul_le_mul_of_nonneg_left he g.sine.le).trans
    rw [g.span]
    linarith only [h₀,mul_le_of_le_one_left g.radius.le (sin_le_one g.α)]
  have h₂ : |cos g.α*z.im| ≤ 2*g.d := by
    rw [abs_mul,abs_of_pos g.cosine]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cos_le_one g.α)).trans hy
  have h₃ : |r*(1-cos g.α)| ≤ g.Y := by
    rw [abs_of_nonneg (mul_nonneg (g.positive hr).le (sub_nonneg.mpr (cos_le_one g.α))),g.rise]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr.2,g.total]) (sub_nonneg.mpr (cos_le_one _))
  rw [local_im]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
    (by linarith only [g.short,g.radius]))

theorem local_touch (hz : z ∈ g.zone) (hr : r ∈ g.interval) :
    |(g.localAt r z).im| < r := (g.local_height hz hr).trans_lt
      (by linarith only [g.small hr,g.radius])

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
