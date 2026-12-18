module

public import StressTensor.Affine.Fixed

/-! The two estimates of unit (4) after pairing against an arbitrary
exterior spin reading. The measurement radius R is fixed for both
terms of the difference while the second cell scale varies on [R,2R]. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open StressTensor.Unit (Regime width_tendsto width_pos)

variable {ν : CriticalState} {ρ : RealTest} {A : Tensor} {η κ l ω δ τ : ℝ}

/-- Actual variable-width measurement, without a choice of magnetic probes. -/
def variableCut (ν : CriticalState) (ρ : RealTest) (A : Tensor)
    (l ω R S : ℝ) (G : SpinConfiguration → ℝ) :=
  cut ν ρ A G R (side l S) (cutoff l ω S)

theorem CutComparison.change (h : CutComparison ν ρ A η κ)
    (hr : Regime l ω δ τ) (hη : 0 < η) (hκ : 0 < κ)
    (hτ : τ ≤ l*η) (ht : τ ≤ (1-l)*κ - 4*l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ℝ, R ≤ S → S ≤ 2*R →
      ∀ T, Outside R T → ∀ G, SpinLocal T G →
      |variableCut ν ρ A l ω R S G - variableCut ν ρ A l ω R R G| ≤
        C * R^(-τ) * size ν G := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((3+η)/ω)
  have hn := ((div_lt_iff₀' hr.cutoff_pos).mp hN).le
  obtain ⟨B,r,c,hB,hc,hx⟩ := h N
  refine ⟨B * (3 * (3:ℝ)^η + 16 * (1/2:ℝ)^(-κ)),by positivity,?_⟩
  filter_upwards [eventual_admissible hr r hc,loss_bound hr hη hκ hτ ht hn]
    with R ha hb S hS hs T hT G hG
  refine (hx _ _ _ _ _ (ha S hS hs) T hT _ hG).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hb S hS hs) hB).trans_eq (mul_assoc _ _ _).symm)
    (size_nonneg ν G)

theorem BoundedCut.power (h : BoundedCut ν ρ A κ)
    (hr : Regime l ω δ τ) (hκ : 0 < κ) (ht : τ ≤ (1-l)*κ - 4*l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ T, Outside R T → ∀ G, SpinLocal T G →
        |variableCut ν ρ A l ω R R G| ≤ C * size ν G := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((3+(0:ℝ))/ω)
  have hn := ((div_lt_iff₀' hr.cutoff_pos).mp hN).le
  obtain ⟨C,c,hC,hc,hx⟩ := h N
  have hl : Tendsto (fun R : ℝ => 16 * (1/2:ℝ)^(-κ) * R^(-τ)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop hr.power).const_mul (16*(1/2:ℝ)^(-κ))
  refine ⟨C * 3,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), (side_tendsto hr.width_lt_one).eventually hx,
    eventual_admissible hr 1 (lt_min hc one_pos), width_bounds hr.width_pos hr.width_lt_one,
    hl.eventually_le_const one_pos] with R hp he ha hw hs T hT G hG
  have h₂ : R ≤ 2*R := by linarith
  have h₁ := ha R le_rfl h₂
  have hi := he (side_odd l R) R (cutoff l ω R) h₁.radius
    (h₁.small.trans (min_le_left _ _)) h₁.cutoff h₁.fits T hT G hG
  have hu := translation_loss h₁.radius hκ ht (hw R le_rfl h₂).1 le_rfl
  have htail := tail_loss hp le_rfl (width_pos l R) le_rfl
    (h₁.small.trans (min_le_right _ _)) hr.cutoff_pos hn
  rw [Real.rpow_zero] at htail
  refine hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le)
    (size_nonneg ν G))
  rw [side_cast,cutoff]
  linarith only [hu,hs,htail]

end StressTensor.Affine
end
