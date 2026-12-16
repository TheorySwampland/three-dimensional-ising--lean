module

public import UniqueCFT.Conformal.Spectrum.Transfer

/-! Fourier coordinates for insertion at a time slice. The independent
physical momenta are indexed by the original points. The positive energy
condition and the exponential cutoffs use cumulative time components. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction MeasureTheory
open QFTInfra.Foundation QFTModel.Ising3D
open scoped SchwartzMap

variable {m : ℕ}

def momenta {n : ℕ} : Config 2 n ≃L[ℝ] Config 2 n :=
  (flattenCLEquivReal n 3).trans (section43CumulativeTailMomentumCLE 2 n)

def totalTail (ξ : Config 2 m) : ℝ := ∑ i, ξ i 0

def physics {n : ℕ} : Test 2 n →L[ℂ] Test 2 n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flattenCLEquivReal n 3)).comp
    (physicsFourierFlatCLM.comp (OSReconstruction.flattenSchwartzNPoint (d := 2)))

theorem physics_apply (ψ : Test 2 m) (ξ : Config 2 m) :
    physics ψ ξ = physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint ψ)
      (flattenCLEquivReal m 3 ξ) := rfl

theorem frequency_momenta (ψ : Test 2 m) (ξ : Config 2 m) :
    section43FrequencyRepresentative 2 m ψ (momenta ξ) = physics ψ ξ := by
  rw [section43FrequencyRepresentative, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, momenta,
    ContinuousLinearEquiv.trans_apply, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

def spatial (f : RealTest) (s : ℝ) (y : Fin 2 → ℝ) : ℂ :=
  ∫ z : Fin 2 → ℝ, Complex.exp (Complex.I * ∑ i, (z i : ℂ) * (y i : ℂ)) *
    (f (Fin.cons s z) : ℂ)

def damping (t r : ℝ) : ℂ := Complex.exp (-((t : ℂ) * (r : ℂ)))

def insertFrequency (f : RealTest) (s c b : ℝ) (ψ : Test 2 m)
    (ξ : Config 2 (m+1)) : ℂ :=
  damping c (ξ 0 0 + totalTail (Fin.tail ξ)) * damping b (totalTail (Fin.tail ξ)) *
    spatial f s (Fin.tail (ξ 0)) * physics ψ (Fin.tail ξ)

end UniqueCFT.GNS.Spectrum.Wick
end
