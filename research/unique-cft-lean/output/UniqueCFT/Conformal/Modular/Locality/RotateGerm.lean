module

public import UniqueCFT.Conformal.Modular.Locality.RotateLocal

/-! A fixed gap in height contains a whole neighborhood of the
corresponding plane germ. This remains true after a time translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open MeasureTheory Set Metric Coupling QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

theorem height_neg (e : Circle) (z : ℂ) : height (-e) z = -height e z := by
  simp [height]

theorem height_germ (e : Circle) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    localGerm {z | β+r < height e z} ≤ localField {x | β < heightAt e x} := by
  refine (localGerm_le_planeGerm _).trans ((planeGerm_le_localField _
    (show 0 < r/3 by positivity)).trans (localField_mono ?_))
  intro x hx
  obtain ⟨_,⟨z,hz,rfl⟩,hd⟩ := mem_thickening_iff.mp hx
  change β+r < height e z at hz
  change β < heightAt e x
  linarith [(abs_le.mp (heightAt_dist e x z)).1]

theorem leftTurn_germ (e : Circle) (α : ℝ) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Measurable[localField positiveTime,localGerm {z | -(α-r) < height (-e) z}]
      (tick s ∘ leftTurn e α) := by
  refine ((tick_height e s (fun t => t < α)).comp (leftTurn_local e α)).mono le_rfl ?_
  have he := height_germ (-e) (-α) hr
  rwa [show -α+r = -(α-r) by ring,show {x | -α < heightAt (-e) x} = {x | heightAt e x < α} by
    ext x; simp [heightAt,height_neg]] at he

theorem rightTurn_germ (e : Circle) (β : ℝ) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Measurable[localField positiveTime,localGerm {z | β+r < height e z}]
      (tick s ∘ rightTurn e β) :=
  ((tick_height e s (fun t => β < t)).comp (rightTurn_local e β)).mono le_rfl
    (height_germ e β hr)

theorem rightTurn_ball (e : Circle) (b : ℂ) {r : ℝ} (hr : 0 < r) :
    Measurable[localField positiveTime,localGerm (ball b r)]
      (rightTurn e (height e b - 2*r)) := by
  refine (rightTurn_local e _).mono le_rfl ((localGerm_mono ?_).trans
    (height_germ e (height e b - 2*r) hr))
  intro z hz
  change height e b - 2*r + r < height e z
  linarith [(abs_le.mp (height_dist e z b)).1,mem_ball.mp hz]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ

theorem leftTurn_preserving (e : Circle) (α : ℝ) :
    MeasurePreserving (leftTurn e α) μ.toMeasure μ.toMeasure :=
  ((tilt e).preserving hμ).comp
    ((tick_preserving hμ (-α)).comp (timeMirror.preserving hμ))

theorem rightTurn_preserving (e : Circle) (β : ℝ) :
    MeasurePreserving (rightTurn e β) μ.toMeasure μ.toMeasure :=
  ((tilt e).preserving hμ).comp (tick_preserving hμ (-β))

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
