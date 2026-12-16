module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic functions from separated secant slopes

The mixed difference of the secant slope is tested only on rectangles
whose horizontal interval lies strictly to the left of the vertical one.
There is no continuity or measurability assumption on the function.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- On long intervals, moving the left endpoint changes the secant slope
by an amount independent of the right endpoint. -/
def SeparatedSecant (f : F → F) (a : F) : Prop :=
  ∀ x₀ x₁ y₀ y₁ : F, x₀ < x₁ → x₁ + a < y₀ → y₀ < y₁ →
    (f y₁ - f x₁) / (y₁ - x₁) - (f y₁ - f x₀) / (y₁ - x₀) =
    (f y₀ - f x₁) / (y₀ - x₁) - (f y₀ - f x₀) / (y₀ - x₀)

variable {f g : F → F} {a : F}

theorem SeparatedSecant.sub (hf : SeparatedSecant f a) (hg : SeparatedSecant g a) :
    SeparatedSecant (fun x => f x - g x) a := by
  intro x₀ x₁ y₀ y₁ hx h hy
  simp only [sub_div]
  have h₁ := hf x₀ x₁ y₀ y₁ hx h hy
  have h₂ := hg x₀ x₁ y₀ y₁ hx h hy
  simp only [sub_div] at h₁ h₂
  linarith only [h₁, h₂]

omit [IsStrictOrderedRing F] in
private theorem secant_poly (A B C x y : F) (h : x < y) :
    ((A*y^2 + B*y + C) - (A*x^2 + B*x + C)) / (y-x) = A*(y+x) + B := by
  apply (div_eq_iff (sub_ne_zero.mpr h.ne')).mpr
  ring

theorem separatedSecant_quadratic (ha : 0 ≤ a) (A B C : F) :
    SeparatedSecant (fun x => A*x^2 + B*x + C) a := by
  intro x₀ x₁ y₀ y₁ hx h hy
  have hu : x₁ < y₀ := by linarith
  rw [secant_poly _ _ _ _ _ (hu.trans hy), secant_poly _ _ _ _ _ (hx.trans (hu.trans hy)),
    secant_poly _ _ _ _ _ hu, secant_poly _ _ _ _ _ (hx.trans hu)]
  ring

/-- A right ray and one anchor determine the function everywhere. -/
theorem SeparatedSecant.eq_zero (h : SeparatedSecant f a) (ha : 0 ≤ a)
    (h₀ : f 0 = 0) {t : F} (ht : ∀ y, t < y → f y = 0) (x : F) : f x = 0 := by
  obtain ⟨y, hy⟩ := exists_gt (max t (max a (x+a)))
  obtain ⟨z, hz⟩ := exists_gt y
  obtain ⟨hty, ha', hx⟩ := max_lt_iff.mp hy |>.imp_right max_lt_iff.mp
  have he : (f z - f x) / (z-x) - (f z - f 0) / (z-0) =
      (f y - f x) / (y-x) - (f y - f 0) / (y-0) := by
    rcases lt_trichotomy 0 x with hpos | rfl | hneg
    · exact h 0 x y z hpos hx hz
    · simp
    · apply neg_inj.mp
      simpa only [neg_sub] using h x 0 y z hneg (by simpa using ha') hz
  simp only [ht z (hty.trans hz), ht y hty, h₀, sub_self, zero_div, sub_zero] at he
  have hxy : x < y := by linarith
  have hp := (div_eq_div_iff (sub_ne_zero.mpr (hxy.trans hz).ne')
    (sub_ne_zero.mpr hxy.ne')).mp he
  apply (mul_eq_zero.mp (show f x * (z-y) = 0 by linarith only [hp])).resolve_right
  exact sub_ne_zero.mpr hz.ne'

/-- The separated four-point relation characterizes a quadratic on the
whole line. The gap can be arbitrarily large. -/
theorem quadratic_of_secant (ha : 0 ≤ a) (h : SeparatedSecant f a) :
    ∃ A B C : F, ∀ x, f x = A*x^2 + B*x + C := by
  obtain ⟨t, ht⟩ := exists_gt (1+a)
  let A := (f t - f 1) / (t-1) - (f t - f 0) / (t-0)
  let B := f 1 - f 0 - A
  let P := fun x => A*x^2 + B*x + f 0
  have hP : SeparatedSecant P a := separatedSecant_quadratic ha _ _ _
  have ht' (y : F) (hy : t < y) : f y - P y = 0 := by
    have h₁ : 1 < y := by linarith
    have h₀ : 0 < y := zero_lt_one.trans h₁
    have he : (f y - f 1) / (y-1) - (f y - f 0) / y = A := by
      simpa only [sub_zero, A] using h 0 1 t y zero_lt_one ht hy
    have hn := sub_ne_zero.mpr h₁.ne'
    field_simp at he
    dsimp only [P, B]
    linarith only [he]
  refine ⟨A, B, f 0, fun x => sub_eq_zero.mp ?_⟩
  exact (h.sub hP).eq_zero ha (by simp [P]) ht' x

end UniqueCFT
end
