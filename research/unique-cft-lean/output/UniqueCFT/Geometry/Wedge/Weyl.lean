module

public import UniqueCFT.Geometry.Wedge.Flow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null rotations and the shear of a parabolic flow

The single central phase in the Weyl product is preserved by the shear.
Two choices of cone apex suffice to recover the entire action.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

variable {G : Type*} [Group G]

/-- In the metric du dv − dx² the pair (a,b) acts by
x ↦ x + a + bu and v ↦ v + 2bx + b²u + ab. -/
structure Weyl (G : Type*) [Group G] where
  vertical : Flow G
  op : ℝ → ℝ → G
  product : ∀ a b d e,
    op a b * op d e = vertical (b*d-a*e) * op (a+d) (b+e)
  central : ∀ a b t, Commute (op a b) (vertical t)

namespace Weyl

variable (W : Weyl G) {Q : Flow G}

@[simp] theorem zero : W.op 0 0 = 1 := by
  have he := W.product 0 0 0 0
  simp only [zero_mul, sub_self, Flow.zero, one_mul, add_zero] at he
  exact mul_left_cancel (he.trans (mul_one _).symm)

@[simp] theorem inv (a b : ℝ) : (W.op a b)⁻¹ = W.op (-a) (-b) := by
  apply mul_left_cancel (a := W.op a b)
  rw [mul_inv_cancel, W.product, add_neg_cancel, add_neg_cancel,
    show b * -a - a * -b = 0 by ring, W.zero, Flow.zero, one_mul]

def ShearAt (Q : Flow G) (τ a b : ℝ) : Prop :=
  Q τ * W.op a b = W.op a (b + τ*a) * Q τ

/-- Each apex gives the shear on a line in the parameter plane. -/
structure ApexLaw (Q : Flow G) : Prop where
  central : ∀ s t, Commute (Q s) (W.vertical t)
  pivot : ∀ τ R, 0 < R → 0 < 1-τ*R → ∀ η, W.ShearAt Q τ (R*η) ((1-τ*R)*η)

variable {W} {τ a b d e : ℝ}

theorem ShearAt.add (h : W.ShearAt Q τ a b) (k : W.ShearAt Q τ d e)
    (hc : ∀ t, Commute (Q τ) (W.vertical t)) : W.ShearAt Q τ (a+d) (b+e) := by
  unfold ShearAt at *
  have he : Q τ * (W.op a b * W.op d e) =
      W.op a (b+τ*a) * W.op d (e+τ*d) * Q τ := by
    rw [← mul_assoc, h, mul_assoc, k, mul_assoc]
  rw [W.product, W.product, show (b+τ*a)*d-a*(e+τ*d) = b*d-a*e by ring,
    show (b+τ*a)+(e+τ*d) = (b+e)+τ*(a+d) by ring, ← mul_assoc, (hc _).eq,
    mul_assoc, mul_assoc] at he
  exact mul_left_cancel he

theorem ApexLaw.shear (h : W.ApexLaw Q) (τ a b : ℝ) : W.ShearAt Q τ a b := by
  let R := 1 / (4 * (|τ| + 1))
  have hr : 0 < R := by unfold R; positivity
  have hk : τ*R < 1/2 := by
    unfold R
    have hp : 0 < 4 * (|τ| + 1) := by positivity
    field_simp
    linarith only [le_abs_self τ, abs_nonneg τ]
  let c := 2 * (b + τ*a) - a/R
  let d := a/R - (b + τ*a)
  have hx : R*c + 2*R*d = a := by
    unfold c d
    field_simp
    ring
  have hy : (1-τ*R)*c + (1-τ*(2*R))*d = b := by
    have hcd : c+d = b+τ*a := by unfold c d; ring
    linarith only [hcd, congrArg (τ * ·) hx]
  have hc := h.pivot τ R hr (by linarith) c
  have hd := h.pivot τ (2*R) (by positivity) (by linarith) d
  have hm := hc.add hd (h.central τ)
  rwa [hx, hy] at hm

theorem ApexLaw.rotation (h : W.ApexLaw Q) (τ b : ℝ) : Commute (Q τ) (W.op 0 b) := by
  show Q τ * W.op 0 b = W.op 0 b * Q τ
  simpa only [ShearAt, mul_zero, add_zero] using h.shear τ 0 b

/-- Coordinates are the coefficients of a y² + 2 b y + c. -/
def normalForm (W : Weyl G) (Q : Flow G) (a b c : ℝ) : G :=
  W.vertical c * W.op 0 b * Q a

theorem ApexLaw.normal_mul (h : W.ApexLaw Q) (a b c d e f : ℝ) :
    W.normalForm Q a b c * W.normalForm Q d e f =
      W.normalForm Q (a+d) (b+e) (c+f) := by
  unfold normalForm
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ (Q a), (h.central a f).eq,
    ← mul_assoc, mul_assoc _ (W.op 0 b), (W.central 0 b f).eq, ← mul_assoc, ← W.vertical.add,
    mul_assoc _ (Q a), (h.rotation a e).eq, ← mul_assoc, mul_assoc _ (W.op 0 b),
    W.product, mul_zero, zero_mul, sub_zero, Flow.zero, one_mul, add_zero, mul_assoc,
    ← Q.add]

theorem ApexLaw.normal_commute (h : W.ApexLaw Q) (a b c d e f : ℝ) :
    Commute (W.normalForm Q a b c) (W.normalForm Q d e f) := by
  show _ * _ = _ * _
  rw [h.normal_mul, h.normal_mul, add_comm a, add_comm b, add_comm c]

/-- Translate the apex by z in the transverse direction. -/
theorem ApexLaw.translate (h : W.ApexLaw Q) (a z : ℝ) :
    W.op z 0 * Q a * (W.op z 0)⁻¹ = W.normalForm Q a (-(a*z)) (a*z^2) := by
  have hs := h.shear a (-z) 0
  unfold ShearAt at hs
  rw [W.inv, neg_zero, mul_assoc, hs, ← mul_assoc, W.product, zero_add, zero_add,
    add_neg_cancel, show 0 * -z - z * (a * -z) = a*z^2 by ring, mul_neg]
  rfl

end Weyl
end UniqueCFT.Geometry.Wedge
end
