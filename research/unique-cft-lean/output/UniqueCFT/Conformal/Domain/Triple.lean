module

public import UniqueCFT.Conformal.Domain.HalfPlane

/-! Propagation from a real three-dimensional box to the point with
all three imaginary coordinates equal to u. No joint holomorphy is
needed, only the one-variable half-plane bounds in succession. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Complex
open scoped Real

/-- Length and location bounds on a real boundary interval. -/
structure Interval (d R : ℝ) where
  left : ℝ
  right : ℝ
  width : d ≤ right - left
  left_bound : |left| + 1 ≤ R
  right_bound : |right| + 1 ≤ R

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B d R u L : ℝ}

/-- The analytic estimates required of a one-dimensional time orbit. -/
structure UpperBound (F : ℂ → E) (B : ℝ) : Prop where
  hol : DifferentiableOn ℂ F {w : ℂ | 0 < w.im}
  cont : ContinuousOn F {w : ℂ | 0 ≤ w.im}
  bound : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B

theorem UpperBound.map {F : ℂ → E} (h : UpperBound F B)
    (T : E →L[ℂ] E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    UpperBound (fun z => T (F z)) B where
  hol := T.differentiable.comp_differentiableOn h.hol
  cont := T.continuous.comp_continuousOn h.cont
  bound z hz := (hT _).trans (h.bound z hz)

def vertical (u : ℝ) : ℂ := (u : ℂ) * I

@[simp] theorem vertical_im (u : ℝ) : (vertical u).im = u := by simp [vertical]

theorem UpperBound.decay {F : ℂ → E} (h : UpperBound F B)
    (J : Interval d R) (hd : 0 < d) (hu : 0 < u) (hu' : u ≤ 1) (hL : 0 ≤ L)
    (he : ∀ t ∈ Ioo J.left J.right, ‖F t‖ ≤ B * Real.exp (-L)) :
    ‖F (vertical u)‖ ≤ B * Real.exp (-(L * (intervalRate d R * u))) := by
  have hn : ‖vertical u‖ ≤ 1 := by simpa [vertical, abs_of_pos hu] using hu'
  have h₁ : ‖vertical u - J.left‖ ≤ R := by
    rw [norm_sub_rev]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add_right hn _).trans J.left_bound
  have h₂ : ‖(J.right : ℂ) - vertical u‖ ≤ R := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add_right hn _).trans J.right_bound
  simpa only [vertical_im] using halfPlane_decay h.hol h.cont h.bound he hL J.width hd
    (by simpa only [vertical_im] using hu : 0 < (vertical u).im) h₁ h₂

/-- The three slices used successively, including their partial boundary values. -/
structure TubeBound (F : ℂ → ℂ → ℂ → E) (B : ℝ) : Prop where
  first : ∀ b c : ℝ, UpperBound (fun z => F z b c) B
  second : ∀ a c : ℝ, 0 < a → UpperBound (fun z => F (vertical a) z c) B
  third : ∀ a b : ℝ, 0 < a → 0 < b → UpperBound (F (vertical a) (vertical b)) B

variable {F : ℂ → ℂ → ℂ → E}

theorem TubeBound.map (h : TubeBound F B) (T : E →L[ℂ] E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    TubeBound (fun z w v => T (F z w v)) B where
  first b c := (h.first b c).map T hT
  second a c ha := (h.second a c ha).map T hT
  third a b ha hb := (h.third a b ha hb).map T hT

/-- On a real box one sign of the modular spectrum is suppressed. -/
def BoxDecay (F : ℂ → ℂ → ℂ → E) (B L d R : ℝ) : Prop :=
  ∃ J K N : Interval d R, ∀ a ∈ Ioo J.left J.right, ∀ b ∈ Ioo K.left K.right,
    ∀ c ∈ Ioo N.left N.right, ‖F a b c‖ ≤ B * Real.exp (-L)

/-- The exponent loses precisely three powers of relative time. -/
theorem TubeBound.decay (h : TubeBound F B) (he : BoxDecay F B L d R)
    (hd : 0 < d) (hR : 0 < R) (hu : 0 < u) (hu' : u ≤ 1) (hL : 0 ≤ L) :
    ‖F (vertical u) (vertical u) (vertical u)‖ ≤
      B * Real.exp (-(L * (intervalRate d R)^3 * u^3)) := by
  obtain ⟨J, K, N, h₀⟩ := he
  have hr := intervalRate_pos hd hR
  let q := intervalRate d R * u
  have hq : 0 ≤ q := mul_nonneg hr.le hu.le
  have h₁ (b : ℝ) (hb : b ∈ Ioo K.left K.right) (c : ℝ) (hc : c ∈ Ioo N.left N.right) :
      ‖F (vertical u) b c‖ ≤ B * Real.exp (-(L * q)) :=
    (h.first b c).decay J hd hu hu' hL (fun a ha => h₀ a ha b hb c hc)
  have h₂ (c : ℝ) (hc : c ∈ Ioo N.left N.right) :
      ‖F (vertical u) (vertical u) c‖ ≤ B * Real.exp (-(L * q * q)) :=
    (h.second u c hu).decay K hd hu hu' (mul_nonneg hL hq) (fun b hb => h₁ b hb c hc)
  refine ((h.third u u hu hu).decay N hd hu hu'
    (mul_nonneg (mul_nonneg hL hq) hq) h₂).trans_eq ?_
  unfold q
  ring_nf

end UniqueCFT.Diamond.Domain
end
