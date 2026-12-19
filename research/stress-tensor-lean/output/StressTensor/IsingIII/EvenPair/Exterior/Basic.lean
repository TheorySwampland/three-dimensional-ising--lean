module

public import StressTensor.IsingIII.EvenPair.Mode
public import StressTensor.IsingIII.EvenPair.Radial.Basic
public import UniqueCFT.Conformal.Radial.ProductRadius
public import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! A concentric sphere projection as a contraction on local readings.
The lifted planar centers use the Euclidean radial metric. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Exterior

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII StressTensor.IsingIII.EvenPair
open scoped Topology InnerProductSpace

def shellMap (μ : FieldLaw) (X : Plane.Place) (h u : ℝ) :
    localSpace μ (insideAt (Plane.join 0 X) h) →L[ℝ]
      localSpace μ (insideAt (Plane.join 0 X) u) :=
  ((sphereAt μ (Plane.join 0 X) u).starProjection.comp
    (localSpace μ (insideAt (Plane.join 0 X) h)).subtypeL).codRestrict _
      (fun f => sphereAt_inside μ _ _ ((sphereAt μ _ u).starProjection_apply_mem f.val))

theorem shellMap_apply (μ : FieldLaw) (X : Plane.Place) (h u : ℝ)
    (f : localSpace μ (insideAt (Plane.join 0 X) h)) :
    (shellMap μ X h u f).val = (sphereAt μ (Plane.join 0 X) u).starProjection f.val := rfl

theorem shellMap_norm (μ : FieldLaw) (X : Plane.Place) (h u : ℝ) :
    ‖shellMap μ X h u‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact (sphereAt μ (Plane.join 0 X) u).norm_starProjection_apply_le f.val

variable {h u t : ℝ}

theorem inside_mono (X : Plane.Place) (hu : h ≤ u) :
    insideAt (Plane.join 0 X) h ⊆ insideAt (Plane.join 0 X) u :=
  fun _ hx => lt_of_lt_of_le hx hu

theorem above_subset (X : Plane.Place) (ht : u ≤ t) :
    RealTime.above t ⊆ outsideAt (Plane.join 0 X) u := by
  intro x hx
  have he := (norm_le_pi_norm (x - Plane.join 0 X) 0).trans (norm_le_euclidean_radius _)
  rw [Real.norm_eq_abs, Pi.sub_apply, Plane.join_zero, sub_zero] at he
  exact (ht.trans_lt (show t < x 0 from hx)).trans_le ((le_abs_self _).trans he)

theorem left_exterior (X Y : Plane.Place) (hu : 0 < u) (hxy : 4*u < dist X Y) :
    insideAt (Plane.join 0 Y) u ⊆ outsideAt (Plane.join 0 X) u := by
  have he := (Plane.foot_le (Plane.join 0 X - Plane.join 0 Y)).trans (norm_le_euclidean_radius _)
  rw [Plane.foot_sub, Plane.foot_join, Plane.foot_join, ← dist_eq_norm] at he
  exact separated_ball ((show u + u ≤ dist X Y by linarith only [hu, hxy]).trans he)

#check @shellMap
#print axioms shellMap
#check @shellMap_apply
#print axioms shellMap_apply
#check @shellMap_norm
#print axioms shellMap_norm
#check @inside_mono
#print axioms inside_mono
#check @above_subset
#print axioms above_subset
#check @left_exterior
#print axioms left_exterior

end StressTensor.IsingIII.EvenPair.Exterior
end
