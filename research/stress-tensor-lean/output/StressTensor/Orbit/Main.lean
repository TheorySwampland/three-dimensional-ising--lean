module

public import StressTensor.Orbit.Realized
public import StressTensor.Orbit.Strong
public import StressTensor.Orbit.Bound

/-! Strong transfer for finite products of common-orbit readings and
their continuum smoothings, with any repetitions of the windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Cone
open scoped Topology

def MeanSquare {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (g : Ω → ℝ) : Prop :=
  MemLp g 2 P ∧ (∀ᶠ n in atTop, MemLp (X n) 2 P) ∧
    Tendsto (fun n => ∫ ω, (X n ω - g ω)^2 ∂P) atTop (𝓝 0)

variable {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ η : FieldLaw} {K : CorrelationKernel}
    {z : ℝ → NormalizationFactor} {A : WightmanFamily 2} {Δ : ℝ}
    {R : ℝ} {seed : Seed} {k : ℕ} {d : Fin k → Fin 4} {f : Fin k → Point 2 → ℝ}
    {J : Fin k → TemperedField → ℝ}

theorem realized_product
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hw : ∀ i, Window (d i) R (f i))
    (hj : ∀ i, Mollifies μ seed (d i) R (f i) (J i)) :
    MeanSquare (Coupling.law μ) (fun n ω => ∏ i, realized w P (d i) R (f i) n ω)
      (fun ω => ∏ i, J i ω.1) := by
  have hm i n := measurable_realized w P (hw i) n
  have ht := Route.tendstoInMeasure_prod hm (fun i => realized_limit hc w hK P (hw i) (hj i))
  refine fourth_to_strong (fun n => Finset.measurable_prod _ (fun i _ => hm i n)) ht ?_
  refine BoundedMean.product_fourth (k := k*2) hm ?_ (by rw [Fintype.card_fin])
  intro i
  rw [← Nat.mul_assoc]
  exact realized_moments w hK P (hw i) (2*k)

theorem smooth_product
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (hw : ∀ i, Window (d i) R (f i)) (hj : ∀ i, Mollifies μ seed (d i) R (f i) (J i))
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hl : Tendsto s atTop (𝓝 0)) :
    MeanSquare μ.toMeasure (fun n ω => ∏ i, smoothSum seed (s n) (hs n) (d i) R (f i) ω)
      (fun ω => ∏ i, J i ω) := by
  have hm i n := measurable_smoothSum seed (s n) (hs n) (d i) R (hw i).continuous.measurable
  have ht := Route.tendstoInMeasure_prod hm (fun i => hj i s hs hl)
  refine fourth_to_strong (fun n => Finset.measurable_prod _ (fun i _ => hm i n)) ht ?_
  refine BoundedMean.product_fourth (k := 2^k*2) hm ?_
    (by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right 2 Nat.lt_two_pow_self.le)
  intro i
  rw [← Nat.mul_assoc,← pow_succ']
  exact smoothSum_moments w hK seed (hw i) (k+1) s hs hl

theorem exists_strong
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (r : Seed) {d : Fin 4} {f : Point 2 → ℝ} (hw : Window d R f) :
    ∃ H : TemperedField → ℝ, Measurable H ∧ Observed w H ∧ Mollifies μ r d R f H ∧
      (∀ P : ∀ n, Grid (mesh n), MeanSquare (Coupling.law μ)
        (realized w P d R f) (H ∘ Prod.fst)) ∧
      ∀ (s : ℕ → ℝ) (hs : ∀ n, 0 < s n), Tendsto s atTop (𝓝 0) →
        MeanSquare μ.toMeasure (fun n => smoothSum r (s n) (hs n) d R f) H := by
  obtain ⟨B,_,hb⟩ := hw.bound
  obtain ⟨δ,hδ,hg⟩ := hw.single_gap
  let P n := floorGrid (w.limit.1.1 n)
  obtain ⟨H,hm,ht,hj⟩ := joint_limit hc w hK P r hw.positive hw.continuous.measurable hb hδ hg
  refine ⟨H,hm,⟨fun n => Route.orbitAverage ν p (P n) R ![d] (fun x => f (x 0)),fun n =>
    Route.orbitAverage_all _ _ _ _ _ _ (w.limit.1.1 n),ht⟩,hj,?_,?_⟩
  · intro Q
    exact fourth_to_strong (measurable_realized w Q hw) (realized_limit hc w hK Q hw hj)
      (realized_moments w hK Q hw 2)
  intro s hs hl
  exact fourth_to_strong (fun n => measurable_smoothSum r (s n) (hs n) d R hw.continuous.measurable)
    (hj s hs hl) (smoothSum_moments w hK r hw 1 s hs hl)

end StressTensor.Orbit
end
