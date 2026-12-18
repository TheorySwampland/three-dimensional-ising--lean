module

public import StressTensor.Affine.Estimate
public import StressTensor.Affine.Exterior
public import StressTensor.Ward.Coupling

/-! Projection of the true noisy increment to a spin reading. Only
second moments are used. The same contraction applies to differences
evaluated on one pair of Gaussian channels. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (L2Bound integral_abs_le_of_sq)
open UniqueCFT.Report.Response (size)
open StressTensor.Mirror (reading_norm_sq)
open StressTensor.Unit (width_tendsto Regime)
open StressTensor.Ward (Noise noise fluctuation fluctuation_memLp fluctuation_mean)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable {ν : CriticalState} {A : Tensor} {l ω δ τ B : ℝ}
    {D E : Finset Site} {s : ℕ} {x : Site}

theorem square_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (h : MemLp F 2 μ) :
    (∫ y, F y ∂μ)^2 ≤ ∫ y, F y ^ 2 ∂μ := by
  have hv := variance_nonneg F μ
  rw [variance_eq_sub h] at hv
  exact sub_nonneg.mp hv

/-- Gaussian contraction under the spin marginal. -/
theorem mean_cost {F : SpinConfiguration → ℝ} {U : SpinConfiguration → Noise D → ℝ}
    (hF : SpinLocal D F) (hU : ∀ σ, MemLp (U σ) 2 (noise D))
    (hlocal : ∀ σ τ, (∀ i ∈ D, σ i = τ i) → U σ = U τ)
    (hmean : ∀ σ, (∫ w, U σ w ∂noise D) = F σ)
    (h : (∫ σ, ∫ w, U σ w ^ 2 ∂noise D ∂ν.val.toMeasure) ≤ B^2) :
    (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ B^2 := by
  have hl : SpinLocal D (fun σ => ∫ w, U σ w ^ 2 ∂noise D) :=
    fun σ τ hst => by dsimp only; rw [hlocal σ τ hst]
  refine (integral_mono (hF.square.integrable ν.val) (hl.integrable ν.val) ?_).trans h
  intro σ
  dsimp only
  rw [← hmean]
  exact square_mean (hU σ)

/-- Fluctuation with the true pair of noises; the restoring affine
velocity vanishes at the chosen site. -/
def noisy (ν : CriticalState) (D : Finset Site) (s : ℕ) (x : Site) (A : Tensor) :=
  fluctuation ν D (strength ν s) (velocity A x) 0 (label D s x) (origin D s x)

theorem noisy_cost
    (h : (∫ σ, ∫ w, noisy ν D s x A σ w ^ 2 ∂noise D ∂ν.val.toMeasure) ≤ B^2) :
    (∫ σ, anchored ν D s x A σ ^ 2 ∂ν.val.toMeasure) ≤ B^2 :=
  mean_cost (anchored_local ν D s x A) (fun σ => fluctuation_memLp _ _ _ _ _ _ _ σ)
    (fun _ _ => Ward.fluctuation_local _ _ _ _ _ _ _ _ _)
    (fun σ => fluctuation_mean _ _ _ _ _ _ _ σ) h

theorem noisy_sub_cost (hd : E ⊆ D)
    (h : (∫ σ, ∫ w, (noisy ν D s x A σ w -
      noisy ν E s x A σ (Ward.restrictNoise hd w)) ^ 2 ∂noise D ∂ν.val.toMeasure) ≤ B^2) :
    (∫ σ, (anchored ν D s x A σ - anchored ν E s x A σ) ^ 2 ∂ν.val.toMeasure) ≤ B^2 := by
  have hp := Ward.restrictNoise_preserving hd
  have hi (σ) : MemLp (noisy ν D s x A σ) 2 (noise D) :=
    fluctuation_memLp _ _ _ _ _ _ _ σ
  have hj (σ) : MemLp (noisy ν E s x A σ ∘ Ward.restrictNoise hd) 2 (noise D) :=
    (fluctuation_memLp _ _ _ _ _ _ _ σ).comp_measurePreserving hp
  refine mean_cost ((anchored_local ν D s x A).sub
    ((anchored_local ν E s x A).mono hd)) (fun σ => (hi σ).sub (hj σ)) ?_ ?_ h
  · intro σ τ hστ
    change _ - (noisy ν E s x A σ ∘ Ward.restrictNoise hd) =
      noisy ν D s x A τ - (noisy ν E s x A τ ∘ Ward.restrictNoise hd)
    unfold noisy
    rw [Ward.fluctuation_local _ _ _ _ _ _ _ σ τ hστ,
      Ward.fluctuation_local _ E _ _ _ _ _ σ τ (fun i hi => hστ i (hd hi))]
  intro σ
  have he : (∫ w, (noisy ν E s x A σ ∘ Ward.restrictNoise hd) w ∂noise D) =
      ∫ w, noisy ν E s x A σ w ∂noise E := by
    have hm : Measurable (noisy ν E s x A σ) := Ward.fluctuation_measurable _ _ _ _ _ _ _ σ
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    rfl
  simp only [Pi.sub_apply]
  rw [integral_sub ((hi σ).integrable (by norm_num)) ((hj σ).integrable (by norm_num)), he]
  exact congrArg₂ (· - ·) (fluctuation_mean _ _ _ _ _ _ _ σ)
    (fluctuation_mean _ _ _ _ _ _ _ σ)

/-- Uniform physical one-cell moment, before multiplication by s⁻³. -/
def MassBound (ν : CriticalState) (A : Tensor) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, Odd s → ∀ M : ℝ, 4 ≤ M →
    (∫ σ, affineIncrement ν s M A σ ^ 2 ∂ν.val.toMeasure) ≤ B^2

/-- The only crop error needed for a fixed exterior probe. -/
def CropBound (ν : CriticalState) (A : Tensor) : Prop :=
  ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ (R M : ℝ), 4 ≤ M → (s:ℝ)*M ≤ R/16 → ∀ x ∈ innerBox R,
      size ν (fun σ => anchored ν (outerBox R) s x A σ -
        anchored ν (translate x (domain s M)) s x A σ) ≤ B * M ^ (-(N:ℝ))

theorem side_tendsto (hl : l < 1) : Tendsto (side l) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(width_tendsto hl).eventually (eventually_ge_atTop (n:ℝ))] with R hR
  exact Nat.cast_le.mp (show (n:ℝ) ≤ (side l R : ℝ) from hR)

theorem profile_size (h : Regime l ω δ τ) (hm : MassBound ν A) :
    (profile ν l ω A).Size ν l ω := by
  obtain ⟨B,hB,hb⟩ := hm
  constructor
  · refine ⟨1,one_pos,?_⟩
    filter_upwards [(width_tendsto h.width_lt_one).eventually (eventually_ge_atTop 1),
      (cutoff_tendsto h).eventually (eventually_ge_atTop 1)] with R hr hu
    exact ⟨one_le_mul_of_one_le_of_one_le hr hu, by simp only [profile,cutoff,one_mul,le_refl]⟩
  refine ⟨B,hB,?_⟩
  filter_upwards [(side_tendsto h.width_lt_one).eventually hb,
    (cutoff_tendsto h).eventually (eventually_ge_atTop 4)] with R hr hu
  have hp : 0 < (side l R : ℝ) := by exact_mod_cast side_pos l R
  apply le_of_sq_le_sq _ (mul_nonneg hB (Real.rpow_nonneg hp.le _))
  rw [reading_norm_sq]
  change (∫ σ, ((side l R : ℝ)^(-3:ℝ) *
    affineIncrement ν (side l R) (cutoff l ω R) A σ)^2 ∂ν.val.toMeasure) ≤ _
  simp only [mul_pow, integral_const_mul]
  rw [mul_comm (B^2)]
  exact mul_le_mul_of_nonneg_left (hr (side_odd _ _) _ hu) (sq_nonneg _)

end StressTensor.Affine
end
