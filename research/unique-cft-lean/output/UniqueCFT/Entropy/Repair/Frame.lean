module

public import UniqueCFT.Entropy.Repair.Deficit
public import UniqueCFT.Entropy.Repair.Pair

/-! Local coordinates of a signed contact. The active wing is always
sent to the same left shoulder, after complementing a negative side.
This fixes the comparison for both traversal orders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.CapGraph Geometry.RepairField Sweep MeasureTheory Set Real
open scoped ComplexConjugate

/-- Reorient both coordinates independently. -/
def face (s δ : ℝ) (z : ℂ) : ℂ := Complex.mk (-δ * z.re) (Real.sign s * z.im)

def frame (N : ℝ) (p : Plane) (θ s δ : ℝ) (z : ℂ) : ℂ :=
  turn θ (face s δ z) + asComplex (N • p)

def localSide (A : Set ℂ) (N : ℝ) (p : Plane) (θ s δ : ℝ) :=
  frame N p θ s δ ⁻¹' side A s

theorem continuous_face (s δ : ℝ) : Continuous (face s δ) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul Complex.continuous_re).prodMk
      (continuous_const.mul Complex.continuous_im))

theorem continuous_frame (N : ℝ) (p : Plane) (θ s δ : ℝ) :
    Continuous (frame N p θ s δ) :=
  (continuous_turn.comp (continuous_const.prodMk (continuous_face s δ))).add continuous_const

theorem measurable_side {A : Set ℂ} (ha : MeasurableSet A) (N : ℝ) (p : Plane) (θ s δ : ℝ) :
    MeasurableSet (localSide A N p θ s δ) := by
  apply (continuous_frame N p θ s δ).measurable
  unfold side
  split
  · exact ha
  exact ha.compl

variable {S : Finset Site → ℝ} {s δ φ β N : ℝ}

private theorem pressure_neg (S : Finset Site → ℝ) (A : Set ℂ) (z : ℂ) :
    TwoSided.pressure S A (-z) = TwoSided.pressure S (Neg.neg ⁻¹' A) z := by
  have he (w : ℂ) : rotation (-1 : Circle) w + 0 = -w := by
    simp only [rotation_apply, Circle.coe_neg, Circle.coe_one, neg_one_mul, add_zero]
  have h := TwoSided.pressure_motion (A := Neg.neg ⁻¹' A) (B := A) S (-1) 0
    (fun w => by rw [he]; rfl) z
  rwa [he] at h

theorem pressure_face (hf : Sweep.Inner.FlipInvariant S) (A : Set ℂ)
    (hs : s ≠ 0) (hd : δ = -1 ∨ δ = 1) (z : ℂ) :
    TwoSided.pressure S A (face s δ z) = TwoSided.pressure S (face s δ ⁻¹' A) z := by
  rcases hs.lt_or_gt with hs | hs <;> rcases hd with rfl | rfl
  · have he : face s (-1) = conj := by
      funext w
      apply Complex.ext <;> simp [face, sign_of_neg hs]
    rw [he]
    exact TwoSided.pressure_reflect hf (fun _ => Iff.rfl) _
  · have he : face s 1 = Neg.neg := by
      funext w
      apply Complex.ext <;> simp [face, sign_of_neg hs]
    rw [he]
    exact pressure_neg S A z
  · have he : face s (-1) = id := by
      funext w
      apply Complex.ext <;> simp [face, sign_of_pos hs]
    rw [he]
    rfl
  have he : face s 1 = fun w => -conj w := by
    funext w
    apply Complex.ext <;> simp [face, sign_of_pos hs]
  rw [he, pressure_neg]
  exact TwoSided.pressure_reflect hf (fun _ => Iff.rfl) _

theorem pressure_frame (hf : Sweep.Inner.FlipInvariant S) (A : Set ℂ) (N : ℝ)
    (p : Plane) (θ : ℝ) (hs : s ≠ 0) (hd : δ = -1 ∨ δ = 1) (z : ℂ) :
    TwoSided.pressure S (side A s) (frame N p θ s δ z) =
      TwoSided.pressure S (localSide A N p θ s δ) z := by
  let B := (fun w => turn θ w + asComplex (N • p)) ⁻¹' side A s
  exact (TwoSided.pressure_motion (A := B) (B := side A s) S (Circle.exp (-θ))
    (asComplex (N • p)) (fun _ => Iff.rfl) (face s δ z)).trans (pressure_face hf B hs hd z)

theorem frame_point (p : Plane) (θ : ℝ) (hn : 0 < N) (hs : s ≠ 0)
    (hd : δ = -1 ∨ δ = 1) (hp : β < π) (hφ : φ ∈ Icc 0 β) :
    frame N p θ s δ (-Shoulder.point (N*|s|) β (Shoulder.rise (N*|s|) φ)) =
      asComplex (N • position p θ s δ φ) := by
  rw [Shoulder.point_rise (mul_nonneg hn.le (abs_nonneg _)) hp hφ]
  apply Complex.ext <;> rw [frame]
  · rw [Complex.add_re, turn_re]
    rcases hs.lt_or_gt with hs | hs <;> rcases hd with rfl | rfl <;>
      simp [face, asComplex, Shoulder.rise, RepairField.position, circleArc, arcEnd, normal, sin_add,
        sign_of_neg, sign_of_pos, hs, abs_of_neg, abs_of_pos] <;> ring
  rw [Complex.add_im, turn_im]
  rcases hs.lt_or_gt with hs | hs <;> rcases hd with rfl | rfl <;>
    simp [face, asComplex, Shoulder.rise, RepairField.position, circleArc, arcEnd, normal, cos_add,
      sign_of_neg, sign_of_pos, hs, abs_of_neg, abs_of_pos] <;> ring

end UniqueCFT.Entropy.Repair
end
