module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Fourier
public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Spectrum
public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! Smearing a displacement relative to either adjacent slot. In Fourier
coordinates the outer slot carries the sum of the two momenta. The total
momentum and every remaining spectral constraint are preserved. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube

/-- The relative test as a continuous linear operation on the external test. -/
def outerTest (j : Fin (n+1)) (i : Fin n) (g : SchwartzMap (Point 2) ℂ) :
    Test 2 n →L[ℂ] Test 2 (n+1) where
  toFun f := splitTest j i f g
  map_add' f h := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl
  cont := (continuous_splitTest j i).comp (continuous_id.prodMk continuous_const)

/-- Smear the extra insertion in the relative coordinate with the
external configuration left as a joint test. -/
def relative (D : Test 2 (n+1) →L[ℂ] ℂ) (b : Bool) (i : Fin n) :
    SchwartzMap (Point 2) ℂ →L[ℂ] Test 2 n →L[ℂ] ℂ :=
  let L : SchwartzMap (Point 2) ℂ →ₗ[ℂ] Test 2 n →L[ℂ] Test 2 (n+1) := {
    toFun := outerTest (slot b i) i
    map_add' := fun g h => ContinuousLinearMap.ext fun f => map_add (splitTest _ _ f) g h
    map_smul' := fun c g => ContinuousLinearMap.ext fun f => map_smul (splitTest _ _ f) c g }
  (D.postcomp (Test 2 n)).comp { L with
    cont := ContinuousLinearMap.continuous_of_continuous_uncurry L
      ((continuous_splitTest (slot b i) i).comp (continuous_snd.prodMk continuous_fst)) }

theorem relative_apply (D : Test 2 (n+1) →L[ℂ] ℂ) (b : Bool) (i : Fin n)
    (g : SchwartzMap (Point 2) ℂ) (f : Test 2 n) :
    relative D b i g f = D (splitTest (slot b i) i f g) := rfl

/-- Insert the Fourier transform of the relative window into a momentum test. -/
def liftTest (b : Bool) (i : Fin n) (g : SchwartzMap (Point 2) ℂ) :
    SchwartzMap (Momentum n) ℂ →L[ℂ] SchwartzMap (Momentum (n+1)) ℂ :=
  physicsFourierFlatCLM.comp ((OSReconstruction.flattenSchwartzNPoint (d := 2)).comp
    ((outerTest (slot b i) i g).comp (test n)))

theorem liftTest_apply (b : Bool) (i : Fin n) (g : SchwartzMap (Point 2) ℂ)
    (f : SchwartzMap (Momentum n) ℂ) (p : Momentum (n+1)) :
    liftTest b i g f p = f (merge (slot b i) i p) *
      physicsFourierFlatCLM g (child (slot b i) p) := by
  change physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2)
    (splitTest (slot b i) i (test n f) g)) p = _
  rw [fourier_split, test_fourier]

theorem relative_frequency (D : Test 2 (n+1) →L[ℂ] ℂ) (b : Bool) (i : Fin n)
    (g : SchwartzMap (Point 2) ℂ) (f : SchwartzMap (Momentum n) ℂ) :
    osiiCanonicalFrequencyDistribution (relative D b i g) f =
      osiiCanonicalFrequencyDistribution D (liftTest b i g f) := by
  let F := splitTest (slot b i) i (test n f) g
  change D F = osiiCanonicalFrequencyDistribution D
    (physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) F))
  rw [osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM]
  apply congrArg D
  apply SchwartzMap.ext
  intro x
  change F x = F ((flattenCLEquivReal (n+1) (2+1)).symm
    ((flattenCLEquivReal (n+1) (2+1)) x))
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable {D : Test 2 (n+1) →L[ℂ] ℂ}

theorem relative_spectrum (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+1))
    (osiiCanonicalFrequencyDistribution D)) (b : Bool) (i : Fin n) (g : SchwartzMap (Point 2) ℂ) :
    HasFourierSupportIn (section43WightmanSpectralRegion 2 n)
      (osiiCanonicalFrequencyDistribution (relative D b i g)) := by
  intro f hf
  rw [relative_frequency]
  apply hD
  intro p hp hr
  apply hp
  rw [liftTest_apply, show f (merge (slot b i) i p) = 0 by
    by_contra hn
    exact hf _ hn (merge_spectrum b i hr), zero_mul]

theorem relative_boundary (hD : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+1))
    (osiiCanonicalFrequencyDistribution D)) (b : Bool) (i : Fin n) (g : SchwartzMap (Point 2) ℂ) :
    UniqueCFT.Tube.Boundary (point (relative D b i g)) (relative D b i g) :=
  point_boundary (relative_spectrum hD b i g)

theorem point_relative (D : Test 2 (n+1) →L[ℂ] ℂ) (b : Bool) (i : Fin n)
    (g : SchwartzMap (Point 2) ℂ) (z : Position n) :
    point (relative D b i g) z =
      osiiCanonicalFrequencyDistribution D (liftTest b i g (packet z)) :=
  relative_frequency D b i g _

#check @relative
#print axioms relative
#check @relative_apply
#print axioms relative_apply
#check @liftTest_apply
#print axioms liftTest_apply
#check @relative_frequency
#print axioms relative_frequency
#check @relative_spectrum
#print axioms relative_spectrum
#check @relative_boundary
#print axioms relative_boundary
#check @point_relative
#print axioms point_relative

end StressTensor.IsingIII.OPE.Buffered.Tube
end
