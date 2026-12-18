module

public import StressTensor.Affine.Locality.Pointwise
public import StressTensor.Affine.Locality.Split
public import StressTensor.Affine.Norm.Energy

/-! The two reports may be coupled arbitrarily outside the patch. They
share the same report on the patch, and the law there is changed from
pure noise by the true joint conditional density. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open UniqueCFT.Transfer (shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Translation (IntegralBound)

variable {ν : CriticalState} {D T : Finset Site} {b c : Site → ℝ} {s r : ℕ} {o p₀ : Site}
    {l K C a : ℝ} {u : Site → Point 2} {γ : Site → ℝ}
    {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {U V : Y → Space D} {e : Y → ℝ} {Q : Y × Space D → ℝ}

def changeCost (K C : ℝ) : ℝ :=
  3 * Real.sqrt (K + K + 1 + ((2*C)^2 + (2*C)^2))

local notation "B" => Norm.patch D s l o
local notation "μ" => ρ.prod (stdGaussian (Space D))

theorem paired_score
    (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ i : ↥D, i ∉ B → u i.val = 0 ∧ γ i.val = 0)
    (hbc : ∀ i ∈ B, b i.val = c i.val)
    (hw : shell p₀ r ⊆ stencil D)
    (hr : ∀ i ∈ shell p₀ r, l * s ≤ (latticeRadius (i - o) : ℝ))
    (h : ∀ x, Comparison ν (support B) T p₀ r (outside B b) (outside B c) (U x) (V x) (e x))
    (he : Measurable e) (he' : ∀ x, 0 ≤ e x) (ha : 0 < a) (hE : RpowBound ρ e 8 (a ^ 8))
    (hq : IsDensity μ Q) (mq : Measurable Q) (hq' : ∀ x, 0 < Q x)
    (hQ : RpowBound μ Q 8 K)
    (hD : RpowBound μ (conditionalDensity (Norm.outerPrior ν D c B ∘ V)
      (Norm.innerSignal D c B)) (-16) K)
    (hC : 0 ≤ C) (hcoef : ∀ w, Collision.Reweight ν D b s l o U w →
      Norm.CoefficientBound ρ (fun x ω => Norm.outerPrior ν D b B (U x) ω * w x ω)
        (Norm.innerSignal D b B) (innerTangent D b B u γ) C) :
    L2Bound (densityMeasure μ Q) (fun z =>
      score ν D c u γ (select B z.2 (V z.1)) - score ν D b u γ (select B z.2 (U z.1)))
      (changeCost K C * a) := by
  let p := Norm.outerPrior ν D b B ∘ U
  let q := Norm.outerPrior ν D c B ∘ V
  let S := Norm.innerSignal D b B
  let W := innerTangent D b B u γ
  let w := fun x => tilt ν (outside B b) (outside B c) hw (U x) (V x) (e x)
  have m₁ (i) : Measurable (fun x => p x i) := (measurable_posterior _ _ i).comp hU
  have m₂ (i) : Measurable (fun x => q x i) := (measurable_posterior _ _ i).comp hV
  have h₁ (x i) : 0 ≤ p x i := posterior_nonneg (prior ν D)
    (fun ω => select B 0 (signal D b ω)) (prior_nonneg ν D) (prior_total ν D) (U x) i
  have h₂ (x i) : 0 ≤ q x i := posterior_nonneg (prior ν D)
    (fun ω => select B 0 (signal D c ω)) (prior_nonneg ν D) (prior_total ν D) (V x) i
  have m₁' (x) : ∑ i, p x i = 1 := sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D) _
  have m₂' (x) : ∑ i, q x i = 1 := sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D) _
  have hw' : Collision.Reweight ν D b s l o U w :=
    reweight hw hr hU hV he he'
      (fun x => (h x).relative)
  have hc : Norm.CoefficientBound ρ p S W C := by
    simpa only [mul_one, p, Function.comp_def] using
      hcoef _ (Collision.Reweight.one ν D b s l o U)
  have ht := Norm.conditional_fourth S W m₁ h₁ m₁' hC hc
  have ht' := Norm.conditional_fourth S W (hw'.posterior_measurable hU)
    hw'.posterior_nonneg hw'.total hC (hcoef w hw')
  obtain ⟨hS, hW⟩ := inner_eq hbc u γ
  rw [← hS] at hD
  have hm : RpowBound μ (e ∘ Prod.fst) 8 (a ^ 8) :=
    pull_moment measurePreserving_fst he hE
  have hx := change_l2 hq mq hq' (fun z => density_pos _ _ (h₂ _) (m₂' _) z.2)
    ((Norm.measurable_conditionalScore q S W m₂).sub
      (Norm.measurable_conditionalScore p S W m₁)) ha hQ hD hm ht ht'
    (fun z => (h z.1).pointwise hw (he' z.1) u γ z.2)
  have hcst : changeCost K C * a = 3 * a * Real.sqrt
      (K + K + 1 + ((2*C)^2 + (2*C)^2)) := mul_right_comm _ _ _
  rw [hcst]
  refine hx.congr (.of_forall fun z => ?_)
  dsimp only
  rw [score_select ν c hu, score_select ν b hu, ← hS, ← hW]
  rfl

end StressTensor.Affine.Locality
end
