module

public import StressTensor.Affine.Variable
public import StressTensor.Native.Cut.Source

/-! The exterior bounds in dual form imply a uniform pointwise bound
on the actual finite spin predictor. No loss occurs from a rare exterior
pattern. The projected L² representative agrees almost surely. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Entropy
open UniqueCFT.Report.Response (size)
open StressTensor.Unit (Regime)
open StressTensor.Mirror (Q Q_ae reading reading_ae rim mem_rim Ambient)
open StressTensor.Native.Cut (source raw source_ae source_pair raw_local)

variable {ν : CriticalState} {ρ : RealTest} {A : Tensor} {η κ l ω δ τ R t C : ℝ}
    {D T : Finset Site} {F : SpinConfiguration → ℝ} {u : Ambient ν}

theorem outside_rim (hR : 0 < R) (ht : R/2 ≤ t) : Outside R (rim t) := by
  intro i hi
  rw [Unit.norm_location hR,mem_rim.mp hi,Nat.cast_add,Nat.cast_one]
  exact (lt_div_iff₀ hR).mpr (by linarith only [Nat.lt_floor_add_one t,ht])

/-- A pointwise bound on each possible exterior record, in particular
on configurations outside the support of a designated magnetic probe. -/
theorem prediction_bound (hf : SpinLocal D F)
    (h : ∀ G, SpinLocal T G → |∫ σ, F σ * G σ ∂ν.val.toMeasure| ≤ C * size ν G)
    (σ : SpinConfiguration) : |recordPrediction ν.val D T F σ| ≤ C := by
  let w := readPattern T σ
  have hw := h _ (patternInd_local w)
  have he : (fun τ => recordPrediction ν.val D T F τ * patternInd w τ) =
      fun τ => recordMean ν.val D T F w * patternInd w τ := by
    funext τ
    by_cases ht : τ ∈ cylinder w
    · rw [recordPrediction,show readPattern T τ = w from ht]
    simp [patternInd,ht]
  have hp := UniqueCFT.Report.pattern_positive ν w
  have hs : size ν (patternInd w) = ν.val.toMeasure.real (cylinder w) := patternInd_abs ν w
  rw [← recordPrediction_pair ν.val hf (patternInd_local w), he, integral_const_mul,hs] at hw
  erw [patternInd_mean ν w,abs_mul,abs_of_pos hp] at hw
  exact le_of_mul_le_mul_right hw hp

theorem projection_bound (hf : SpinLocal D F) (hu : u =ᵐ[ν.val.toMeasure] F)
    (h : ∀ G, SpinLocal (rim t) G → |∫ σ, u σ * G σ ∂ν.val.toMeasure| ≤ C * size ν G) :
    ∀ᵐ σ ∂ν.val.toMeasure, |Q ν t u σ| ≤ C := by
  have he : u = reading ν hf := Lp.ext (hu.trans (reading_ae ν hf).symm)
  have hb : ∀ G, SpinLocal (rim t) G →
      |∫ σ, F σ * G σ ∂ν.val.toMeasure| ≤ C * size ν G := by
    intro G hg
    rw [integral_congr_ae (show (fun σ => F σ * G σ) =ᵐ[ν.val.toMeasure]
      (fun σ => u σ * G σ) from hu.symm.mul (.refl _ _))]
    exact h G hg
  rw [he]
  filter_upwards [Q_ae ν t hf] with σ hs
  rw [hs]
  exact prediction_bound hf hb σ

def windowSource (ν : CriticalState) (ρ : RealTest) (A : Tensor) (l ω R S : ℝ) : Ambient ν :=
  source ν ρ R (side l S) (cutoff l ω S) A

theorem BoundedCut.forecast (h : BoundedCut ν ρ A κ)
    (hr : Regime l ω δ τ) (hκ : 0 < κ) (ht : τ ≤ (1-l)*κ - 4*l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ t, R/2 ≤ t →
      ∀ᵐ σ ∂ν.val.toMeasure, |Q ν t (windowSource ν ρ A l ω R R) σ| ≤ C := by
  obtain ⟨B,hB,hb⟩ := h.power hr hκ ht
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,eventual_admissible hr 1 one_pos,eventually_gt_atTop 0]
    with R hu ha hp t ht'
  have hh := ha R le_rfl (by linarith)
  have hc := (by norm_num : (0:ℝ) ≤ 4).trans hh.cutoff
  refine projection_bound (raw_local hp hc hh.fits) (source_ae ν ρ _ _ _ A) ?_
  intro G hG
  rw [windowSource,source_pair (hG.memLp_two ν.val)]
  exact hu _ (outside_rim hp ht') G hG

theorem CutComparison.forecast_change (h : CutComparison ν ρ A η κ)
    (hr : Regime l ω δ τ) (hη : 0 < η) (hκ : 0 < κ)
    (hτ : τ ≤ l*η) (ht : τ ≤ (1-l)*κ - 4*l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ S, R ≤ S → S ≤ 2*R → ∀ t, R/2 ≤ t →
      ∀ᵐ σ ∂ν.val.toMeasure, |Q ν t
        (windowSource ν ρ A l ω R S - windowSource ν ρ A l ω R R) σ| ≤ C * R^(-τ) := by
  obtain ⟨B,hB,hb⟩ := h.change hr hη hκ hτ ht
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,eventual_admissible hr 1 one_pos,eventually_gt_atTop 0]
    with R hu ha hp S hs hs' t ht'
  have hh := ha S hs hs'
  have hc := (by norm_num : (0:ℝ) ≤ 4).trans hh.cutoff
  have hc' := (by norm_num : (0:ℝ) ≤ 4).trans hh.cutoff'
  let X := windowSource ν ρ A l ω R S
  let Y := windowSource ν ρ A l ω R R
  have e : (X-Y : Ambient ν) =ᵐ[ν.val.toMeasure] fun σ =>
      raw ν ρ R (side l S) (cutoff l ω S) A σ -
      raw ν ρ R (side l R) (cutoff l ω R) A σ :=
    (Lp.coeFn_sub X Y).trans ((source_ae ν ρ _ _ _ A).sub (source_ae ν ρ _ _ _ A))
  refine projection_bound ((raw_local hp hc' hh.fits').sub (raw_local hp hc hh.fits)) e ?_
  intro G hG
  have hg := hG.memLp_two ν.val
  have he : (∫ σ, (X - Y : Ambient ν) σ * G σ ∂ν.val.toMeasure) =
      (∫ σ, X σ * G σ ∂ν.val.toMeasure) - ∫ σ, Y σ * G σ ∂ν.val.toMeasure := by
    have hx : Integrable (fun σ => X σ * G σ) ν.val.toMeasure := (Lp.memLp X).integrable_mul hg
    have hy : Integrable (fun σ => Y σ * G σ) ν.val.toMeasure := (Lp.memLp Y).integrable_mul hg
    rw [← integral_sub hx hy]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub X Y] with σ hσ
    rw [hσ,Pi.sub_apply,sub_mul]
  rw [he]
  unfold X Y windowSource
  rw [source_pair hg, source_pair hg]
  exact hu S hs hs' _ (outside_rim hp ht') G hG

end StressTensor.Affine
end
