module

public import StressTensor.Mirror.Shell
public import StressTensor.Contact.Charge
public import UniqueCFT.Lattice.Mixing.Parity

/-! The physical conditional predictor inherits the character of its
input, even pointwise on the finite shell. Here positivity of each
critical cylinder event upgrades the integral identities to pointwise
equalities. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Entropy UniqueCFT.Mixing
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Report (pattern_positive)
open StressTensor.Contact (cube_radius)

variable {S W : Finset Site} {F G : SpinConfiguration → ℝ}
    {c : ℝ} (ν : CriticalState)

theorem single_pattern_pair (hf : SpinLocal W F) (σ : SpinConfiguration) :
    (∫ τ, F τ * patternInd (readPattern W σ) τ ∂ν.val.toMeasure) =
      F σ * ν.val.toMeasure.real (cylinder (readPattern W σ)) := by
  have he : (fun τ => F τ * patternInd (readPattern W σ) τ) =
      fun τ => F σ * patternInd (readPattern W σ) τ := by
    funext τ
    by_cases hτ : τ ∈ cylinder (readPattern W σ)
    · rw [hf τ σ (fun i hi => congrFun hτ ⟨i, hi⟩)]
    simp only [patternInd, Set.indicator_of_notMem hτ, mul_zero]
  rw [he, integral_const_mul]
  exact congrArg (F σ * ·) (patternInd_mean ν (readPattern W σ))

theorem local_ext (hf : SpinLocal W F) (hg : SpinLocal W G)
    (h : ∀ H, SpinLocal W H → (∫ σ, F σ * H σ ∂ν.val.toMeasure) =
      ∫ σ, G σ * H σ ∂ν.val.toMeasure) : F = G := by
  funext σ
  have hh := h _ (patternInd_local (readPattern W σ))
  rw [single_pattern_pair ν hf, single_pattern_pair ν hg] at hh
  exact mul_right_cancel₀ (pattern_positive ν _).ne' hh

theorem prediction_character (g k : SpinConfiguration → SpinConfiguration)
    (hkg : ∀ σ, k (g σ) = σ)
    (hspin : ∀ {T : Finset Site} {H : SpinConfiguration → ℝ}, SpinLocal T H →
      (∫ σ, H (g σ) ∂ν.val.toMeasure) = ∫ σ, H σ ∂ν.val.toMeasure)
    (hl : ∀ {H}, SpinLocal W H → SpinLocal W (fun σ => H (g σ)))
    (hl' : ∀ {H}, SpinLocal W H → SpinLocal W (fun σ => H (k σ)))
    (hf : SpinLocal S F) (he : ∀ σ, F (g σ) = c * F σ) (σ : SpinConfiguration) :
    recordPrediction ν.val S W F (g σ) = c * recordPrediction ν.val S W F σ := by
  let P := recordPrediction ν.val S W F
  have hp : SpinLocal W P := recordPrediction_local _ _ _ _
  have hc : SpinLocal W (fun τ => c * P τ) := fun _ _ hh => congrArg (c * ·) (hp _ _ hh)
  refine congrFun (local_ext ν (hl hp) hc ?_) σ
  intro H hH
  have hu := hspin (hp.product (hl' hH))
  have hv := hspin (hf.product (hl' hH))
  simp only [hkg, he, mul_assoc c, integral_const_mul] at hu hv
  have hpr : (∫ τ, P τ * H τ ∂ν.val.toMeasure) = ∫ τ, F τ * H τ ∂ν.val.toMeasure :=
    recordPrediction_pair ν.val hf hH
  simpa only [mul_assoc c, integral_const_mul, hpr] using
    (hu.trans (recordPrediction_pair ν.val hf (hl' hH))).trans hv.symm

theorem cube_local (a : Cube) (t : ℝ) (hf : SpinLocal (rim t) F) :
    SpinLocal (rim t) (fun σ => F (σ ∘ a.site)) := by
  exact fun _ _ hh => hf _ _ fun x hx => hh _ (by rwa [mem_rim, cube_radius, ← mem_rim])

theorem prediction_cube (a : Cube) (t : ℝ) (hf : SpinLocal S F)
    (he : ∀ σ, F (σ ∘ a.site) = c * F σ) (σ : SpinConfiguration) :
    recordPrediction ν.val S (rim t) F (σ ∘ a.site) =
      c * recordPrediction ν.val S (rim t) F σ :=
  prediction_character ν (fun τ => τ ∘ a.site) (fun τ => τ ∘ a.site.symm)
    (fun τ => funext fun x => congrArg τ (a.site.apply_symm_apply x))
    (fun {_ _} h => a.spin ν h)
    (fun {_} => cube_local a t) (fun {_} => cube_local a⁻¹ t) hf he σ

theorem prediction_even (t : ℝ) (hf : SpinLocal S F)
    (he : ∀ σ, F (fun i => !σ i) = F σ) (σ : SpinConfiguration) :
    recordPrediction ν.val S (rim t) F (fun i => !σ i) = recordPrediction ν.val S (rim t) F σ := by
  let inv (τ : SpinConfiguration) := fun i => !(τ i)
  simpa only [one_mul] using prediction_character ν (c := 1) (W := rim t) inv inv
    (fun τ => funext fun i => Bool.not_not _)
    (fun {_ _} h => h.integral_reversal ν)
    (fun {_} h => h.reversal) (fun {_} h => h.reversal)
    hf (fun τ => (he τ).trans (one_mul _).symm) σ

end StressTensor.Mirror
end
