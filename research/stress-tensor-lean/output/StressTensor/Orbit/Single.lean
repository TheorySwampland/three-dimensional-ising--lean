module

public import StressTensor.Orbit.Regularize
public import StressTensor.Orbit.Transfer

/-! One contribution to the four-term orbit sum, observed on the
actual common spin realization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Separation
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ η : FieldLaw} {K : CorrelationKernel}
    {z : ℝ → NormalizationFactor} {A : WightmanFamily 2} {Δ : ℝ}
    {R B δ : ℝ} {f : Point 2 → ℝ}
    {g h : Fin 4} {u v w y : ℕ → Shift}

theorem pull_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure X} {ρ' : Measure Y} {u : X → Y}
    (hp : MeasurePreserving u ρ ρ') {F : Y → ℝ} (hm : Measurable F) :
    (∫ x, F (u x) ∂ρ) = ∫ y, F y ∂ρ' := by
  have he := integral_map (μ := ρ) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact he.symm

theorem bounded_power {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsFiniteMeasure ρ] {F : X → ℝ} (hm : Measurable F) {C : ℝ}
    (hb : ∀ x, |F x| ≤ C) (k : ℕ) :
    Integrable (fun x => F x ^ k) ρ := by
  refine Integrable.of_bound (hm.pow_const k).aestronglyMeasurable (C^k)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x) k

theorem single
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (w : Transfer.Realization ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (r : Seed) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖) :
    ∃ J : TemperedField → ℝ, Measurable J ∧
      TendstoInMeasure (Coupling.law μ)
        (fun n ω => placed ν p (P n) g h R f 0 (w.spin n ω)) atTop (J ∘ Prod.fst) ∧
      ∀ (s : ℕ → ℝ) (hs : ∀ n, 0 < s n), Tendsto s atTop (𝓝 0) →
        TendstoInMeasure μ.toMeasure (fun n => smooth r (s n) (hs n) g h R f) atTop J := by
  let X n := placed ν p (P n) g h R f 0
  let Y t ht n := regular ν p (P n) r t ht g h R f
  have hx (n) : Measurable (X n) := measurable_placed ν p (P n) g h R hf 0
  have hy t ht n : Measurable (Y t ht n) := measurable_regular ν p (P n) r t ht g h R hf
  refine recover_probability (Coupling.limit_law μ) (fun n => X n ∘ w.spin n)
    (fun t ht n => Y t ht n ∘ w.spin n) (fun t ht => smooth r t ht g h R f)
    (fun n => (hx n).comp (w.measure n).measurable)
    (fun t ht n => (hy t ht n).comp (w.measure n).measurable)
    (fun t ht => measurable_smooth r t ht g h R hf) ?_ ?_ ?_
    (fun t ht => regular_limit w hK P r t ht g h R f hR hf hb) ?_
  · exact fun n => (w.measure n).integrable_comp_of_integrable
      (bounded_power (hx n) (abs_placed_le ν p (P n) g h R f hb 0) 2)
  · exact fun t ht n => (w.measure n).integrable_comp_of_integrable
      (bounded_power (hy t ht n) (abs_regular_le ν p (P n) r t ht g h R hf hb) 2)
  · obtain ⟨M,hM⟩ := placed_sq_bound w.limit hK P hR hf hb hδ hg
    refine ⟨M,?_⟩
    filter_upwards [hM] with n hn
    exact (pull_integral (w.measure n) ((hx n).pow_const 2)).trans_le hn
  intro ε hε
  obtain ⟨τ,hτ,he⟩ := uniform_regular_cost hc w.limit hK P r hR hf hb hδ hg hε
  refine ⟨τ,hτ,?_⟩
  filter_upwards [he] with n hn
  intro t ht hsmall
  exact (pull_integral (w.measure n) (((hy t ht n).sub (hx n)).pow_const 2)).trans_le
    (hn t ht hsmall)

end StressTensor.Orbit
end
