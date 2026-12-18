module

public import StressTensor.Affine.Restriction
public import StressTensor.Affine.Locality.Raw

/-! A localized comparison for one deterministic pair of masks extends
to the entire centered noisy cell. The passage uses the actual shared
priority order and Gaussian pair, with no independence of increments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound noiseMean)
open UniqueCFT.Overlap (varianceScale varianceScale_pos)
open UniqueCFT.Report.Response.Block (cell_subset)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open StressTensor.Ward (restrictNoise)
open Locality (RawShrink Window)

variable {ν : CriticalState} {A : Tensor} {s : ℕ} {y : Site} {D E : Finset Site}
    {α d N B L l : ℝ}

theorem add_center_far (hs : 0 < s) (P : Finset (Label D s y))
    (i : ↥D) (hr : 3*s < latticeRadius (i.val-y)) :
    i ∈ visible D (label D s y) P ↔
      i ∈ visible D (label D s y) (insert (origin D s y) P) := by
  have hn : label D s y i ≠ origin D s y := by
    intro he
    have hu := center_label D s y hs i
    rw [he] at hu
    have hp := mem_box_iff_latticeRadius_le.mp (cell_subset s hu)
    omega
  simp [visible,hn]

theorem strength_valid (ν : CriticalState) (hs : 0 < s) (hα : α ≤ 1) (hd : 1 ≤ d) :
    Locality.Dose ν s d (strength ν s) ∧ (∀ i ∈ D, 0 ≤ strength ν s i) ∧
      (∀ i ∈ D, α ≤ varianceScale ν s * (strength ν s i)^2) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hv := varianceScale_pos ν hp
  refine ⟨fun i => (UniqueCFT.Sharp.amplitude_sq ν hp).trans_le
    (div_le_div_of_nonneg_right hd hv.le),fun i _ => (strength_pos ν s hs i).le,?_⟩
  intro i _
  rw [strength,UniqueCFT.Sharp.amplitude_sq ν hp, mul_one_div, div_self hv.ne']
  exact hα

theorem Locality.RawShrink.padded_bound (hb : RawShrink ν A s α d N B)
    (hα : α ≤ 1) (hd : 1 ≤ d) (hs : 0 < s) (h : E ⊆ D)
    (hL : Window D y L) (hl : Window E y l) (hr : (s:ℝ) ≤ l) (hu : l ≤ L) :
    L2Bound (spinLaw ν D) (fun z =>
      centered ν D (strength ν s) (velocity A y) 0 (label D s y) (origin D s y) z -
      centered ν D (padded E (strength ν s)) (velocity A y) 0 (label D s y) (origin D s y) z)
      (B * (l/s)^(-N)) := by
  obtain ⟨h₁,h₂,h₃⟩ := strength_valid (D := D) ν hs hα hd
  apply centered_sub_bound
  intro P _
  exact hb D E h y L l hr hu hL hl (strength ν s) _ _ h₁ h₂ h₃ (add_center_far hs P)

theorem Locality.RawShrink.noisy (hb : RawShrink ν A s α d N B)
    (hα : α ≤ 1) (hd : 1 ≤ d) (hs : 0 < s) (h : E ⊆ D)
    (hL : Window D y L) (hl : Window E y l) (hr : (s:ℝ) ≤ l) (hu : l ≤ L) :
    L2Bound (ν.val.toMeasure.prod (Ward.noise D))
      (fun z => Affine.noisy ν D s y A z.1 z.2 -
        Affine.noisy ν E s y A z.1 (restrictNoise h z.2)) (B * (l/s)^(-N)) := by
  refine (hb.padded_bound hα hd hs h hL hl hr hu).congr (.of_forall fun z => ?_)
  dsimp only
  rw [centered_pad h]
  rfl

theorem Locality.RawShrink.anchored (hb : RawShrink ν A s α d N B)
    (hα : α ≤ 1) (hd : 1 ≤ d) (hs : 0 < s) (h : E ⊆ D)
    (hL : Window D y L) (hl : Window E y l) (hr : (s:ℝ) ≤ l) (hu : l ≤ L) :
    L2Bound ν.val.toMeasure (fun σ => Affine.anchored ν D s y A σ -
      Affine.anchored ν E s y A σ) (B * (l/s)^(-N)) := by
  have h₁ (b : Site → ℝ) (σ : SpinConfiguration) :
      Integrable (fun w => centered ν D b (velocity A y) 0 (label D s y) (origin D s y) (σ,w))
        (Ward.noise D) :=
    (Ward.fluctuation_memLp ν D b (velocity A y) 0 (label D s y)
      (origin D s y) σ).integrable (by norm_num)
  have ht := hb.padded_bound hα hd hs h hL hl hr hu
  have hm := noiseMean_bound (μ := ν.val.toMeasure) (Γ := Ward.noise D) ht
  refine hm.congr (.of_forall fun σ => ?_)
  dsimp only [noiseMean]
  rw [integral_sub (h₁ _ _) (h₁ _ _), centered_mean, centered_mean, cell_pad h]
  rfl

end StressTensor.Affine
end
