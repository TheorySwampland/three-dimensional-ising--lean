module

public import StressTensor.Affine.FamilyMatrix
public import StressTensor.Ward.Taylor

/-! Exterior projection at the original critical state with the explicit
C² window norm and matrix coefficient bound kept outside the uniform
constant. The same rate applies on every shell beyond the required gap. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Family

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size)
open StressTensor.Affine.Exchange (WindowBound)
open StressTensor.Native.Cut (source source_pair source_ae raw raw_local)
open StressTensor.Mirror (Q Ambient)
open StressTensor.Unit (Regime)

variable {ν : CriticalState} {A : Tensor} {η κ l ω δ τ : ℝ} {ρ : RealTest}

/-- Maximum of the three uniform derivative seminorms in orders zero,
one and two. In particular the zero test is not excluded. -/
def testNorm (ρ : RealTest) : ℝ :=
  max (SchwartzMap.seminorm ℝ 0 0 ρ)
    (max (SchwartzMap.seminorm ℝ 0 1 ρ) (SchwartzMap.seminorm ℝ 0 2 ρ))

theorem window_bound (ρ : RealTest) : WindowBound ρ (testNorm ρ) := by
  refine ⟨le_max_of_le_left (by positivity),?_,?_,?_⟩
  · intro x
    rw [← Real.norm_eq_abs]
    exact (SchwartzMap.norm_le_seminorm ℝ ρ x).trans (le_max_left ..)
  · intro x
    have he := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ ρ 1 x
    rw [norm_iteratedFDeriv_one] at he
    exact he.trans ((le_max_left ..).trans (le_max_right ..))
  intro x y
  have hi := Ward.first_bound ρ y (x-y)
  rw [add_sub_cancel,← sub_sub] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg _))

theorem Compare.full (h : Compare ν A η κ) (hi : Small ρ) : FullComparison ν ρ A η κ := by
  obtain ⟨B,r,c,hB,hc,hx⟩ := h
  have hw := window_bound ρ
  refine ⟨B * testNorm ρ,r,c,mul_nonneg hB hw.nonneg,hc,?_⟩
  intro R s t M L ha T hT G hG
  exact (hx R s t M L ha ρ hi _ hw T hT G hG).trans_eq (by ring)

theorem uniform (h : ∀ A, Compare ν A η κ) (hη : 0 < η) (hκ : 0 < κ) : Uniform ν η κ := by
  refine ⟨hη,hκ,fun A ρ hi => ?_,fun A ρ hi => ?_⟩
  · exact (((h A).full hi).bounded hη hκ
      (rough ρ (mass_bound ν A) (crop_bound ν A))).cut (crop_bound ν A)
  exact cut_comparison (crop_bound ν A) ((h A).full hi)

/-- Unit (4) with one constant for the entire class. The chart and the
exterior start at radii 1/8 and 1/2 respectively. -/
def Forecast (ν : CriticalState) (l ω τ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2*R →
    ∀ t, R/2 ≤ t → ∀ A : Tensor, ∀ H, (∀ i j, |A i j| ≤ H) →
      ∀ ρ : RealTest, Small ρ → ∀ᵐ σ ∂ν.val.toMeasure,
        |Q ν t (windowSource ν ρ A l ω R R) σ| ≤ C * H * testNorm ρ ∧
        |Q ν t (windowSource ν ρ A l ω R S - windowSource ν ρ A l ω R R) σ| ≤
          C * H * testNorm ρ * R^(-τ)

theorem JointBound.forecast (h : JointBound ν l ω τ) (hr : Regime l ω δ τ) :
    Forecast ν l ω τ := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventual_admissible hr 1 one_pos,eventually_gt_atTop 0]
    with R hu ha hp S hs hs' t ht A H hA ρ hi
  have hh := ha S hs hs'
  have hb := (by norm_num : (0:ℝ) ≤ 4).trans hh.cutoff
  have hb' := (by norm_num : (0:ℝ) ≤ 4).trans hh.cutoff'
  have hf := hu S hs hs' A H hA ρ hi _ (window_bound ρ) _ (outside_rim hp ht)
  let X := windowSource ν ρ A l ω R S
  let Y := windowSource ν ρ A l ω R R
  have e : (X-Y : Ambient ν) =ᵐ[ν.val.toMeasure] fun σ =>
      raw ν ρ R (side l S) (cutoff l ω S) A σ -
      raw ν ρ R (side l R) (cutoff l ω R) A σ :=
    (Lp.coeFn_sub X Y).trans ((source_ae ν ρ _ _ _ A).sub (source_ae ν ρ _ _ _ A))
  refine Eventually.and (projection_bound (raw_local hp hb hh.fits) (source_ae ν ρ _ _ _ A) ?_)
    (projection_bound ((raw_local hp hb' hh.fits').sub (raw_local hp hb hh.fits)) e ?_)
  · intro G hG
    rw [windowSource,source_pair (hG.memLp_two ν.val)]
    exact (hf G hG).1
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
  exact (hf G hG).2

end StressTensor.Affine.Family
end
