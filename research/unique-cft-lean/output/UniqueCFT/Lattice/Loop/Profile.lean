module

public import UniqueCFT.Lattice.Loop.Time
public import UniqueCFT.Entropy.Loop.Growth
public import UniqueCFT.Selection.PotentialProfile
public import UniqueCFT.Selection.PotentialShift

/-! Construction of the raw angular profile on the critical Ising plane.
The absolute value bound is quadratic in logarithmic time, uniformly
over the full log-radius square and all positive angles in the band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy.Sweep Selection QFTModel.Ising3D MeasureTheory Set Real

variable {I : ℝ → ℝ → ℝ → ℝ} {η C a b : ℝ}

/-- All profile hypotheses for U reduce to the horizontal force law
and its growth bound. The disk contributions are controlled on the
critical state itself. -/
theorem planeLoopBounds (ν : CriticalState) (hf : ForceControl I η C) (hab : a < b) :
    ∃ B, AngularBounds (loopProfile (planeEntropy ν) I) a b η B 2 := by
  obtain ⟨K, U, hs⟩ := planeLogEstimate ν
  refine ⟨profileWeight (planeEntropy ν) K U C b, hab, hf.positive,
    add_nonneg (diskWeight_nonneg _ hs.constant _ _)
      (mul_nonneg (mul_nonneg pi_pos.le hf.constant) (sq_nonneg _)),
    hf.measurable_profile hs.entropy, Filter.Eventually.of_forall fun _ => hf.monotone _ _, ?_⟩
  have hm : ∀ᵐ z ∂radiusLaw a b, z.1.1 ∈ Ioo a b ∧ z.1.2 ∈ Ioo a b :=
    Measure.quasiMeasurePreserving_fst.ae (labelSquare.interior a b)
  filter_upwards [hm] with z hz β hβ
  exact hf.abs_profile hs hz.1.2.le hz.2.2.le hβ z.2

/-- A profile directly usable by the moving-table selection criteria. -/
def planeAngularProfile (ν : CriticalState) (hf : ForceControl I η C) (hab : a < b)
    {α v p : ℝ} (hα : 0 < α) (hv : 0 < v)
    {ρ : ℝ → ℝ} (hρ : AngleDensity ρ p) (hm : Measurable ρ) : AngularProfile where
  U := loopProfile (planeEntropy ν) I
  ρ := ρ
  a := a
  b := b
  α := α
  η := η
  p := p
  v := v
  C := (planeLoopBounds ν hf hab).choose
  degree := 2
  kernel := hα
  speed := hv
  bounds := (planeLoopBounds ν hf hab).choose_spec
  density := hρ
  measurable := hm

end UniqueCFT
end
