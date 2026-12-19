module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct.Definition
import Mathlib.Topology.Compactness.Compact

/-! A local form of the full angular statement. The neighborhood of a
separated center and its background is taken jointly with the right
limit of the distance. The direction and probability law are quantified
inside that neighborhood. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
open scoped Topology InnerProductSpace ComplexConjugate

variable {Λ : Type*} {n m : ℕ} {K : SeparatedKernel Λ} {σ : Λ}
    {τ : JointField.TensorLabel 2 Λ} {Δ C : ℝ}

/-- The conclusion at one scale, for every admissible angular law. -/
def AtScale (Δ C : ℝ) (K : SeparatedKernel Λ) (σ : Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (x : Config 2 n) (p : Point 2) (r ε : ℝ) : Prop :=
  ∀ e : Point 2, radius e = 1 → ∀ ω : Measure (Point 2), IsProbabilityMeasure ω →
    (∀ᵐ u ∂ω, radius u = 1) →
    (∀ i j : Fin 3, (∫ u, u i * u j ∂ω) = if i = j then (1 : ℝ) / 3 else 0) →
    Integrable (fun u => pair Δ K σ l x p u r) ω ∧
    ‖(pair Δ K σ l x p e r - (∫ u, pair Δ K σ l x p u r ∂ω)) / (r : ℂ) ^ 3 -
      ((-(3 * Δ) / (8 * Real.pi * C) : ℝ) : ℂ) * polarized K τ l x p e‖ < ε

/-- Control in a product neighborhood, with the window of allowed
distances independent of the two angular parameters. -/
def AtPoint (Δ C : ℝ) (K : SeparatedKernel Λ) (σ : Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (x : Config 2 n) (p : Point 2) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ q in 𝓝 (p,x) ×ˢ 𝓝[>] (0 : ℝ), AtScale Δ C K σ τ l q.1.2 q.1.1 q.2 ε

theorem uniform_of_local
    (h : ∀ (n : ℕ) (l : Fin n → Λ) (x : Config 2 n) (p : Point 2),
      Function.Injective (Fin.cons p x) → AtPoint Δ C K σ τ l x p) :
    UniformLimit Δ C K σ τ := by
  intro n l S hS hsep ε hε
  have he : ∀ᶠ q in 𝓝ˢ S ×ˢ 𝓝[>] (0 : ℝ), AtScale Δ C K σ τ l q.1.2 q.1.1 q.2 ε := by
    apply hS.mem_nhdsSet_prod_of_forall
    rintro ⟨p,x⟩ hx
    exact h n l x p (hsep p x hx) ε hε
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp he
  filter_upwards [hB] with r hr p x hx using hAB (Set.mk_mem_prod (subset_of_mem_nhdsSet hA hx) hr)

#check @AtScale
#print axioms AtScale
#check @AtPoint
#print axioms AtPoint
#check @uniform_of_local
#print axioms uniform_of_local

end StressTensor.IsingIII.OPE.Buffered.Observation
end
