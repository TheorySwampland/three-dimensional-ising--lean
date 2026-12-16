module

public import UniqueCFT.Conformal.Magnetic.HeatTranslation
public import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic.Linarith

/-! Translation of a bounded plane germ into an arbitrary open
half-plane. The unit normal is given in physical planar coordinates
and has speed exactly one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Metric Coupling
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ)

theorem measurable_spatial_local (y : Place) (U : Set ℂ) :
    Measurable[localGerm ((fun z : ℂ => z - Complex.mk (y 0) (y 1)) ⁻¹' U), localGerm U]
      (Coupling.shift (join 0 y)) := by
  let F := Homeomorph.subRight (join 0 y)
  let g := Homeomorph.subRight (Complex.mk (y 0) (y 1))
  have hu : UniformContinuous F.symm := uniformContinuous_id.add uniformContinuous_const
  have hl (z : ℂ) : F (planeLift z) = planeLift (g z) := by
    change planeLift z - join 0 y = planeLift (z - Complex.mk (y 0) (y 1))
    ext i
    cases i using Fin.cases with
    | zero => simp [planeLift]
    | succ j =>
      rw [Pi.sub_apply, join_succ]
      fin_cases j <;> simp [planeLift]
  have hm (W : Set (Point 2)) :
      Measurable[localField (F ⁻¹' W), localField W] (Coupling.shift (join 0 y)) := by
    have he : F ⁻¹' W = (fun x => x + join 0 y) '' W := by
      ext x
      exact ⟨fun hx => ⟨x - join 0 y, hx, sub_add_cancel _ _⟩, by
        rintro ⟨z,hz,rfl⟩
        change z + join 0 y - join 0 y ∈ W
        simpa using hz⟩
    rw [he]
    exact measurable_shift_local _ _
  exact measurable_localGerm_of_motion hu hl hm U

def planeNormal (e : Circle) : Place := ![(e : ℂ).im, (e : ℂ).re]

def direction (e : Circle) : Point 2 := join 0 (planeNormal e)

theorem direction_smul (e : Circle) (s : ℝ) :
    s • direction e = join 0 (s • planeNormal e) := by
  ext i
  cases i using Fin.cases <;> simp [direction]

theorem direction_future (e : Circle) :
    Diamond.time + direction e ∈ closedFutureCone 2 ∧
    Diamond.time - direction e ∈ closedFutureCone 2 := by
  have he : (e : ℂ).re * (e : ℂ).re + (e : ℂ).im * (e : ℂ).im = 1 :=
    Circle.normSq_coe e
  have hx : direction e = ![0,(e : ℂ).im,(e : ℂ).re] := by
    ext i
    cases i using Fin.cases with
    | zero => simp [direction]
    | succ j =>
      rw [direction, join_succ]
      fin_cases j <;> rfl
  simp only [hx, closedFutureCone, Set.mem_ofPred_eq, square_eq, Fin.sum_univ_two,
    Pi.add_apply, Pi.sub_apply]
  norm_num [Diamond.time]
  linarith only [he]

theorem translate_ball (e : Circle) (β r s : ℝ) (hs : β + r < s) :
    (fun z : ℂ => z - Complex.mk ((s • planeNormal e) 0) ((s • planeNormal e) 1)) ⁻¹'
      closedBall 0 r ⊆ {z : ℂ | β < ((e : ℂ) * z).im} := by
  let a := Complex.mk ((s • planeNormal e) 0) ((s • planeNormal e) 1)
  have he : (e : ℂ).re * (e : ℂ).re + (e : ℂ).im * (e : ℂ).im = 1 :=
    Circle.normSq_coe e
  have ha : ((e : ℂ) * a).im = s := by
    simp [a, Complex.mul_im, planeNormal]
    linarith only [congrArg (s * ·) he]
  intro z hz
  have hb : ‖z-a‖ ≤ r := by
    rw [← dist_zero_right]
    exact mem_closedBall.mp hz
  have hl := (Complex.abs_im_le_norm ((e : ℂ) * (z-a))).trans
    (show ‖(e : ℂ) * (z-a)‖ ≤ r by rw [norm_mul, Circle.norm_coe, one_mul]; exact hb)
  rw [mul_sub, Complex.sub_im, ha, abs_le] at hl
  exact show β < ((e : ℂ)*z).im by linarith only [hl.1, hs]

end UniqueCFT.GNS.Spectrum.Wick
end
