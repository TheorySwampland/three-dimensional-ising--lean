module

public import UniqueCFT.Geometry.Pulse.Short.Retreat
public import UniqueCFT.Geometry.Pulse.Short.Gauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A tapered nonnegative displacement and its pullback from path to
physical coordinates. The minimum of the two cutoff arguments preserves
the Lipschitz constant exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Set

variable {a L ε m δ M D x p : ℝ} {g f : ℝ → ℝ}

def UnitSlope (f : ℝ → ℝ) : Prop := ∀ x y, |f x-f y| ≤ |x-y|

theorem UnitSlope.neg (h : UnitSlope f) : UnitSlope (-f) := by
  intro x y
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm (f y)]
  exact h x y

theorem UnitSlope.min (h : UnitSlope f) (k : UnitSlope g) :
    UnitSlope (fun x => min (f x) (g x)) :=
  fun x y => (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h x y) (k x y))

theorem UnitSlope.const_sub (h : UnitSlope f) (c : ℝ) : UnitSlope (fun x => c-f x) := by
  intro x y
  rw [sub_sub_sub_cancel_left,abs_sub_comm (f y)]
  exact h x y

theorem UnitSlope.sub_const (h : UnitSlope f) (c : ℝ) : UnitSlope (fun x => f x-c) := by
  intro x y
  rw [sub_sub_sub_cancel_right]
  exact h x y

def gate (D M u : ℝ) : ℝ := M/D * min D (max 0 u)

namespace gate

variable {u v : ℝ}

theorem nonneg (hd : 0 < D) (hm : 0 ≤ M) (u : ℝ) : 0 ≤ gate D M u :=
  mul_nonneg (div_nonneg hm hd.le) (le_min hd.le (le_max_left _ _))

theorem le (hd : 0 < D) (hm : 0 ≤ M) (u : ℝ) : gate D M u ≤ M :=
  (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hm hd.le)).trans_eq
    (div_mul_cancel₀ _ hd.ne')

theorem zero (hd : 0 < D) (M : ℝ) (hu : u ≤ 0) : gate D M u = 0 := by
  rw [gate,max_eq_left hu,min_eq_right hd.le,mul_zero]

theorem full (hd : 0 < D) (M : ℝ) (hu : D ≤ u) : gate D M u = M := by
  rw [gate,min_eq_left (hu.trans (le_max_right _ _)),div_mul_cancel₀ _ hd.ne']

theorem lip (hd : 0 < D) (hm : 0 ≤ M) (u v : ℝ) :
    |gate D M u - gate D M v| ≤ M/D * |u-v| := by
  rw [gate,gate,← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hm hd.le)]
  refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans ?_) (div_nonneg hm hd.le)
  simp only [sub_self,abs_zero,max_le_iff]
  exact ⟨abs_nonneg _,(abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (by simp) le_rfl)⟩

end gate

/-- Cut off at the shoulders and outside the selected set. -/
def window (L D : ℝ) (f : ℝ → ℝ) (p : ℝ) := min (depth L p-8*D) (4*D-f p)

theorem window_lip (L D : ℝ) (h : UnitSlope f) : UnitSlope (window L D f) :=
  ((show UnitSlope (depth L) from depth_lip L).sub_const _).min (h.const_sub _)

theorem window_full (hd : 0 < D) (hp : 9*D ≤ depth L p) (hu : f p ≤ 3*D) :
    gate D M (window L D f p) = M :=
  gate.full hd _ (le_min (by linarith only [hp]) (by linarith only [hu]))

namespace Track

variable (e : Track a L ε m g) (b : Gauge a ε)

def band (_hf : UnitSlope f) (_hm : 0 ≤ M) (x : ℝ) :=
  gate b.reach M (window L b.reach f (e.coord.symm x))

theorem band_lip (hf : UnitSlope f) (hm : 0 ≤ M) (x y : ℝ) :
    |e.band b hf hm x-e.band b hf hm y| ≤ M/b.width * |x-y| := by
  have ha := b.positive
  have he := b.fraction
  refine (gate.lip ha hm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (((window_lip L b.reach hf) _ _).trans (e.inverse x y)) (div_nonneg hm ha.le)).trans_eq ?_
  rw [b.ratio]
  field_simp

theorem band_zero (hf : UnitSlope f) (hm : 0 ≤ M) (hx : depth L (e.coord.symm x) ≤ 8*b.reach) :
    e.band b hf hm x = 0 :=
  gate.zero b.positive _ (min_le_of_left_le (sub_nonpos.mpr hx))

theorem band_inside (hf : UnitSlope f) (hm : 0 ≤ M) (hx : e.band b hf hm x ≠ 0) :
    8*b.reach < depth L (e.coord.symm x) ∧ f (e.coord.symm x) < 4*b.reach :=
  ⟨lt_of_not_ge (fun h => hx (e.band_zero b hf hm h)),
    lt_of_not_ge fun h => hx (gate.zero b.positive _
      (min_le_of_right_le (sub_nonpos.mpr h)))⟩

def shift (hf : UnitSlope f) (hm : 0 ≤ M) : Shift L where
  val := e.band b hf hm
  nonneg _ := gate.nonneg b.positive hm _
  lip := ⟨_,e.band_lip b hf hm⟩
  near := by
    refine ⟨b.width,b.width_pos,fun x hx => ?_⟩
    apply e.band_zero b hf hm
    by_contra! hn
    have hd := e.depth_lower (le_trans (by have := b.positive; positivity) hn.le)
    rw [OrderIso.apply_symm_apply] at hd
    rw [b.ratio] at hx
    have ht := mul_lt_mul_of_pos_left hn e.fraction
    linarith only [hd,ht,hx,mul_pos e.fraction b.positive]

theorem band_closed (hf : UnitSlope f) (hm : 0 ≤ M)
    (hx : x ∈ tsupport (e.shift b hf hm).val) : 8*b.reach ≤ depth L (e.coord.symm x) := by
  have h : IsClosed {x | 8*b.reach ≤ depth L (e.coord.symm x)} :=
    isClosed_le continuous_const (by
      have hc := e.coord.symm.continuous
      unfold depth
      fun_prop)
  exact closure_minimal (fun y hy => (e.band_inside b hf hm hy).1.le) h hx

end Track
end UniqueCFT.Geometry.Pulse.Short
end
