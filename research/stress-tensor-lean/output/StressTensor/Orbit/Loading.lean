module

public import StressTensor.Orbit.Raw
public import StressTensor.Orbit.Single
public import StressTensor.Cone.Loading
public import StressTensor.Route.Polynomial.Regular.Fatou

/-! Every admissible mirror window has a common limiting observable for
the exact grid-orbit sum and all positive smoothing sequences. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Separation StressTensor.Route StressTensor.Cone
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ η : FieldLaw} {K : CorrelationKernel}
    {z : ℝ → NormalizationFactor} {A : WightmanFamily 2} {Δ : ℝ}
    {R B δ : ℝ} {f : Point 2 → ℝ} {d : Fin 4}

theorem joint_limit
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (r : Seed) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ g x, f x ≠ 0 → δ ≤ ‖act g x - act (op g d) x‖) :
    ∃ J : TemperedField → ℝ, Measurable J ∧
      TendstoInMeasure (Coupling.law μ)
        (fun n => orbitAverage ν p (P n) R ![d] (fun x => f (x 0)) ∘ w.spin n)
        atTop (J ∘ Prod.fst) ∧ Mollifies μ r d R f J := by
  choose J hm h₁ h₂ using fun g => single hc w hK P r hR hf hb hδ (hg g)
  refine ⟨fun ω => ∑ g, J g ω,Finset.measurable_sum _ (fun i _ => hm i),?_,?_⟩
  · have h := Route.tendstoInMeasure_sum
      (fun g n => (measurable_placed ν p (P n) g (op g d) R hf 0).comp
        (w.measure n).measurable) h₁
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    exact sum_placed ν p (P n) d R hf hb (w.spin n ω)
  intro s hs ht
  exact Route.tendstoInMeasure_sum
    (fun g n => measurable_smooth r (s n) (hs n) g (op g d) R hf)
    (fun g => h₂ g s hs ht)

theorem loading
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (r : Seed) : Loading w r := by
  intro d R f hw
  obtain ⟨B,_,hb⟩ := hw.bound
  obtain ⟨δ,hδ,hg⟩ := hw.single_gap
  let P n := floorGrid (w.limit.1.1 n)
  obtain ⟨J,_,h₁,h₂⟩ := joint_limit hc w hK P r hw.positive hw.continuous.measurable hb hδ hg
  exact ⟨J,⟨fun n => orbitAverage ν p (P n) R ![d] (fun x => f (x 0)),
    fun n => orbitAverage_all _ _ _ _ _ _ (w.limit.1.1 n), h₁⟩,h₂⟩

end StressTensor.Orbit
end
