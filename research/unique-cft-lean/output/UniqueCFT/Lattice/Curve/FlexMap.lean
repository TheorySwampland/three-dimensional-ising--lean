module

public import UniqueCFT.Lattice.Loop.ContactGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change of signed transverse coordinate with two prescribed
positive levels. Measuring the lengths in the three successive pieces
of each half-line gives both the strict increase and the Lipschitz
estimate in one calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

structure Bend (p : LineCut) (a b : ℝ) : Prop where
  low : 5*p.ρ/4 ≤ a
  gap : a + p.ρ/4 ≤ b
  high : b ≤ 7*p.ρ/4

namespace Bend

variable {p : LineCut} {a b : ℝ} (h : p.Bend a b)

include h in
theorem pos : 0 < a := by linarith only [h.low,p.pos]

include h in
theorem lt : a < b := by linarith only [h.gap,p.pos]

def first (a x : ℝ) := min (max 0 x) a
def middle (a b x : ℝ) := min (max a x) b - a
def last (b x : ℝ) := max b x - b

private theorem lengths (ha : 0 ≤ a) (hb : a ≤ b) (x : ℝ) :
    first a x + middle a b x + last b x = max 0 x := by
  have h₁ := min_add_max (max 0 x) a
  have h₂ := min_add_max (max a x) b
  rw [max_comm 0 x,max_assoc,max_eq_right ha,max_comm x a,max_comm x 0] at h₁
  rw [max_comm a x,max_assoc,max_eq_right hb,max_comm x b,max_comm x a] at h₂
  unfold first middle last
  linarith only [h₁,h₂]

private def rate (p : LineCut) (a b : ℝ) :=
  min ((5*p.ρ/4)/a) ((p.ρ/4)/(b-a))

def halfMap (p : LineCut) (a b x : ℝ) :=
  (5*p.ρ/4)/a * first a x + (p.ρ/4)/(b-a) * middle a b x + last b x

def map (_ : p.Bend a b) (x : ℝ) := halfMap p a b x - halfMap p a b (-x)

include h

private theorem rates :
    0 < rate p a b ∧ rate p a b ≤ 1 ∧ (5*p.ρ/4)/a ≤ 1 ∧ (p.ρ/4)/(b-a) ≤ 1 := by
  have h₁ := (div_le_one h.pos).mpr h.low
  have h₂ := (div_le_one (sub_pos.mpr h.lt)).mpr (by linarith only [h.gap] :
    p.ρ/4 ≤ b-a)
  have hr := p.pos
  have ha := h.pos
  have hb := sub_pos.mpr h.lt
  exact ⟨lt_min (by positivity) (by positivity),(min_le_left _ _).trans h₁,h₁,h₂⟩

private theorem increment {x y : ℝ} (hxy : x ≤ y) :
    rate p a b * (max 0 y - max 0 x) ≤ halfMap p a b y - halfMap p a b x ∧
    halfMap p a b y - halfMap p a b x ≤ max 0 y - max 0 x := by
  have h₁ : 0 ≤ first a y - first a x :=
    sub_nonneg.mpr (min_le_min (max_le_max le_rfl hxy) le_rfl)
  have h₂ : 0 ≤ middle a b y - middle a b x := sub_nonneg.mpr
    (sub_le_sub (min_le_min (max_le_max le_rfl hxy) le_rfl) le_rfl)
  have h₃ : 0 ≤ last b y - last b x := sub_nonneg.mpr
    (sub_le_sub (max_le_max le_rfl hxy) le_rfl)
  have he : max 0 y - max 0 x =
      (first a y - first a x) + (middle a b y - middle a b x) + (last b y - last b x) := by
    rw [← lengths h.pos.le h.lt.le y,← lengths h.pos.le h.lt.le x]
    ring
  obtain ⟨_,h₀,hu,hv⟩ := h.rates
  unfold halfMap
  rw [he,mul_add,mul_add]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right
        (show rate p a b ≤ (5*p.ρ/4)/a from min_le_left _ _) h₁,
      mul_le_mul_of_nonneg_right
        (show rate p a b ≤ (p.ρ/4)/(b-a) from min_le_right _ _) h₂,
      mul_le_mul_of_nonneg_right h₀ h₃]
  linarith only [mul_le_mul_of_nonneg_right hu h₁,mul_le_mul_of_nonneg_right hv h₂]

private theorem bounds {x y : ℝ} (hxy : x ≤ y) :
    rate p a b * (y-x) ≤ h.map y - h.map x ∧ h.map y - h.map x ≤ y-x := by
  have he (z : ℝ) : max 0 z - max 0 (-z) = z := by
    rcases le_total 0 z with hz|hz
    · rw [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz),sub_zero]
    rw [max_eq_left hz,max_eq_right (neg_nonneg.mpr hz),zero_sub,neg_neg]
  obtain ⟨h₁,h₂⟩ := h.increment hxy
  obtain ⟨h₃,h₄⟩ := h.increment (neg_le_neg hxy)
  unfold map
  constructor
  · linarith only [h₁,h₃,congrArg (rate p a b * ·) (he x),congrArg (rate p a b * ·) (he y)]
  linarith only [h₂,h₄,he x,he y]

theorem strict : StrictMono h.map := by
  intro x y hxy
  exact sub_pos.mp ((mul_pos h.rates.1 (sub_pos.mpr hxy)).trans_le (h.bounds hxy.le).1)

theorem lip (x y : ℝ) : |h.map x - h.map y| ≤ |x-y| := by
  rcases le_total x y with hxy|hxy
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr (h.strict.monotone hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (h.bounds hxy).2
  rw [abs_of_nonneg (sub_nonneg.mpr (h.strict.monotone hxy)),abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact (h.bounds hxy).2

theorem zero : h.map 0 = 0 := by simp only [map,neg_zero,sub_self]

theorem neg (x : ℝ) : h.map (-x) = -h.map x := by
  rw [map,map,neg_neg,neg_sub]

theorem map_a : h.map a = 5*p.ρ/4 := by
  have ha := h.pos.le
  have hb := h.lt.le
  have hn : -a ≤ a := (neg_nonpos.mpr ha).trans ha
  simp only [map,halfMap,first,middle,last,max_eq_right ha,max_eq_left (neg_nonpos.mpr ha),
    min_self,max_self,min_eq_left hb,max_eq_left hb,max_eq_left hn,max_eq_left (hn.trans hb),
    min_eq_left ha,sub_self,mul_zero,add_zero,sub_zero,div_mul_cancel₀ _ h.pos.ne']

theorem map_b : h.map b = 3*p.ρ/2 := by
  have ha := h.pos.le
  have hb := h.lt.le
  have hp := ha.trans hb
  have hn : -b ≤ a := (neg_nonpos.mpr hp).trans ha
  simp only [map,halfMap,first,middle,last,max_eq_right hp,max_eq_left (neg_nonpos.mpr hp),
    min_self,max_self,min_eq_left hb,min_eq_right hb,max_eq_right hb,max_eq_left hn,
    max_eq_left (hn.trans hb),min_eq_left ha,sub_self,mul_zero,add_zero,sub_zero,
    div_mul_cancel₀ _ h.pos.ne',div_mul_cancel₀ _ (sub_pos.mpr h.lt).ne']
  ring

end Bend
end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
