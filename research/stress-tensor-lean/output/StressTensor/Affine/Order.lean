module

public import StressTensor.Affine.Coupled
public import StressTensor.Affine.Mass

/-! Cell increments in the product of the actual spin law and the common
Gaussian pair. Centering is by this same product expectation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound averageIncrement averageIncrement_apply
  averageIncrement_sub cellIncrement)
open UniqueCFT.Entropy (readPattern)
open Ward (noise fluctuation reveal)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : CriticalState)
  (D : Finset Site) (b : Site → ℝ) (u : Site → Point 2) (γ : Site → ℝ)
  (p : ↥D → ι) (i : ι)

abbrev CouplingSpace (D : Finset Site) := SpinConfiguration × Ward.Noise D

def spinLaw (ν : CriticalState) (D : Finset Site) := ν.val.toMeasure.prod (noise D)

instance spinLaw_probability (ν : CriticalState) (D : Finset Site) :
    IsProbabilityMeasure (spinLaw ν D) := by unfold spinLaw; infer_instance

def patternPair (D : Finset Site) (z : CouplingSpace D) : Sample D :=
  (readPattern (stencil D) z.1, z.2)

theorem patternPair_preserving :
    MeasurePreserving (patternPair D) (spinLaw ν D) (law ν D) :=
  (pattern_preserving ν D).prod (MeasurePreserving.id (noise D))

def masked (A : Finset ι) := spinScore ν b u γ (visible D p A)

def contrast : CouplingSpace D → ℝ := averageIncrement (masked ν D b u γ p) i

def centered : CouplingSpace D → ℝ := fun z => fluctuation ν D b u γ p i z.1 z.2

theorem contrast_eq (z : CouplingSpace D) :
    contrast ν D b u γ p i z = reveal ν D b u γ p i z.1 z.2 := by
  simp only [contrast,Ward.reveal_eq,averageIncrement_apply,masked,spinScore,
    cellIncrement,Pi.sub_apply]

theorem contrast_lp : MemLp (contrast ν D b u γ p i) 2 (spinLaw ν D) := by
  have he : contrast ν D b u γ p i = increment ν D b u γ p i ∘ patternPair D :=
    funext (contrast_eq _ _ _ _ _ _ _)
  rw [he]
  exact (increment_lp _ _ _ _ _ _ _).comp_measurePreserving (patternPair_preserving ν D)

theorem contrast_mean :
    (∫ z, contrast ν D b u γ p i z ∂spinLaw ν D) =
      ∫ σ, uncentered ν D b u γ p i σ ∂ν.val.toMeasure := by
  have hi := (contrast_lp ν D b u γ p i).integrable (by norm_num)
  rw [spinLaw, integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [contrast_eq,reveal]
    exact increment_integral ν D b u γ p i σ)

theorem centered_eq (z : CouplingSpace D) :
    centered ν D b u γ p i z = contrast ν D b u γ p i z -
      ∫ t, contrast ν D b u γ p i t ∂spinLaw ν D := by
  rw [contrast_mean,contrast_eq]
  rfl

theorem centered_lp : MemLp (centered ν D b u γ p i) 2 (spinLaw ν D) := by
  simp only [funext (centered_eq ν D b u γ p i)]
  exact (contrast_lp ν D b u γ p i).sub (memLp_const _)

theorem centered_mean (σ : SpinConfiguration) :
    (∫ w, centered ν D b u γ p i (σ,w) ∂noise D) = cell ν D b u γ p i σ :=
  Ward.fluctuation_mean _ _ _ _ _ _ _ _

variable (c : Site → ℝ) {K : ℝ}

theorem centered_sub_bound
    (h : ∀ P, i ∉ P → L2Bound (spinLaw ν D)
      (fun z => (masked ν D b u γ p (insert i P) z - masked ν D b u γ p P z) -
        (masked ν D c u γ p (insert i P) z - masked ν D c u γ p P z)) K) :
    L2Bound (spinLaw ν D) (fun z => centered ν D b u γ p i z - centered ν D c u γ p i z) K := by
  have hx := average_bound (F := masked ν D b u γ p - masked ν D c u γ p) i
    (μ := spinLaw ν D) (B := K) (fun P hp => (h P hp).congr (.of_forall fun z => by
      simp only [cellIncrement, Pi.sub_apply]
      ring))
  rw [averageIncrement_sub] at hx
  have he : L2Bound (spinLaw ν D)
      (fun z => contrast ν D b u γ p i z - contrast ν D c u γ p i z) K := hx
  refine (center_bound he).congr (.of_forall fun z => ?_)
  dsimp only
  rw [centered_eq, centered_eq,
    integral_sub ((contrast_lp _ _ _ _ _ _ _).integrable (by norm_num))
      ((contrast_lp _ _ _ _ _ _ _).integrable (by norm_num))]
  ring

end StressTensor.Affine
end
