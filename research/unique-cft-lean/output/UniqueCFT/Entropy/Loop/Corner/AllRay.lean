module

public import UniqueCFT.Entropy.Loop.Corner.Line
public import UniqueCFT.Entropy.Loop.Corner.LowerBound
public import UniqueCFT.Entropy.Loop.Fillet.Positive
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reparametrize the slanted ray by the distance to its tangent
point. Bisector reflection puts every angle on the same horizontal
ray, and the height measure supplies the sine factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M s β γ y x : ℝ}


def leftReading (S : Finset Site → ℝ) (s β y : ℝ) :=
  pressure S (left s β) (-point s β y)

def sideReading (S : Finset Site → ℝ) (s β x : ℝ) :=
  sin β * pressure S (left s β) (x : ℂ)

theorem corner_rise_eq (hb : β ∈ Ioo 0 (π/2)) (s : ℝ) :
    rise s β = (2*s - rise s β) * tan (β/2)^2 := by
  have hc : cos β ≠ -1 := by linarith only [acute_cosine hb]
  rw [rise,cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq β hc]
  field_simp
  ring

theorem arc_abscissa (hb : β ∈ Ioo 0 (π/2)) (hy : y ≤ rise s β) :
    abscissa s β y = √(y*(2*s-y)) := by
  have hh := hy.trans ((corner_rise_eq hb s).le.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hy _) (sq_nonneg _)))
  rw [abscissa,reach,ite_eq_left hh]

theorem side_abscissa (hb : β ∈ Ioo 0 (π/2)) (s : ℝ) (hx : 0 < x) :
    abscissa s β (rise s β + sin β*x) = s*sin β + cos β*x := by
  let y := rise s β + sin β*x
  have hy : rise s β < y := lt_add_of_pos_right _ (mul_pos (acute_sine hb) hx)
  have hh := (mul_le_mul_of_nonneg_right (sub_le_sub_left hy.le (2*s))
    (sq_nonneg (tan (β/2)))).trans_lt ((corner_rise_eq hb s).symm.trans_lt hy)
  apply mul_left_cancel₀ (acute_sine hb).ne'
  rw [abscissa,reach,ite_eq_right (not_le.mpr hh),tangent_eq hb,rise]
  linarith only [congrArg (fun v => s*v) (sin_sq_add_cos_sq β)]

theorem side_mirror (hb : β ∈ Ioo 0 (π/2)) (s : ℝ) (hx : 0 < x) :
    -point s β (rise s β + sin β*x) = mirror s β (x : ℂ) := by
  apply Complex.ext
  · rw [mirror_re,point,side_abscissa hb s hx]
    simp only [Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.I_re,Complex.I_im]
    ring
  rw [mirror_im,point]
  simp only [Complex.neg_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_im,Complex.I_re,Complex.I_im,rise]
  ring

theorem side_eq (hf : Inner.FlipInvariant S) (hb : β ∈ Ioo 0 (π/2))
    (s : ℝ) (hx : 0 < x) :
    leftReading S s β (rise s β + sin β*x) = pressure S (left s β) (x : ℂ) := by
  rw [leftReading,side_mirror hb s hx,mirror_pressure hf _ ⟨hb.1,hb.2.trans (half_lt_self pi_pos)⟩]

theorem side_change (hf : Inner.FlipInvariant S) (hb : β ∈ Ioo 0 (π/2)) (s : ℝ) :
    (IntegrableOn (leftReading S s β) (Ioi (rise s β)) ↔
      IntegrableOn (sideReading S s β) (Ioi 0)) ∧
    (∫ y in Ioi (rise s β), leftReading S s β y) =
      ∫ x in Ioi 0, sideReading S s β x := by
  let f (x : ℝ) := rise s β + sin β*x
  have hp := acute_sine hb
  have hi : StrictMono f := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hp) _
  have he : f '' Ioi 0 = Ioi (rise s β) := by
    ext y
    refine ⟨?_,fun hy => ⟨(y-rise s β)/sin β, div_pos (sub_pos.mpr hy) hp,?_⟩⟩
    · rintro ⟨x,hx,rfl⟩
      exact lt_add_of_pos_right _ (mul_pos hp hx)
    unfold f
    rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivWithinAt f (sin β) (Ioi 0) x := by
    have hh := (((hasDerivAt_id' x).const_mul (sin β)).const_add (rise s β))
    rw [mul_one] at hh
    exact hh.hasDerivWithinAt
  have ht : EqOn (fun x => |sin β| • leftReading S s β (f x)) (sideReading S s β) (Ioi 0) :=
    fun x hx => by
      dsimp only [f]
      rw [smul_eq_mul,abs_of_pos hp,sideReading,side_eq hf hb s hx]
  rw [← he,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    hi.injective.injOn,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi.injective.injOn]
  exact ⟨⟨fun h => h.congr_fun ht measurableSet_Ioi,
    fun h => h.congr_fun ht.symm measurableSet_Ioi⟩,setIntegral_congr_fun measurableSet_Ioi ht⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
