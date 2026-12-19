module

public import StressTensor.IsingIII.QuarterTurn.Spectral.Window

/-! The actual graph of the spectral exponential is the strong limit
graph of the imaginary modular windows. The low-frequency vectors are
a graph approximation for every vector in its domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Spectral

open Filter MeasureTheory Hilbert6.Spectral
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (smooth)
open scoped Topology InnerProductSpace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Hilbert6.Spectral.Unbounded

section

variable {X : Type*} [MeasurableSpace X] (μ : ProjectionValuedMeasure X H)
    {f u : X → ℂ}

private theorem bounded_apply (hu : u ∈ BddMeasurable X)
    (ξ : H) (hξ : ξ ∈ integralDomain μ u) :
    pmapIntegral μ u ⟨ξ, hξ⟩ = μ.integral u ξ := by
  obtain ⟨_, he⟩ := LinearPMap.ext_iff.mp (pmapIntegral_of_bddMeasurable μ hu)
  rw [@he ξ hξ Submodule.mem_top]
  rfl

/-- A bounded cutoff whose product with the weight is bounded sends the
entire space into the domain of the unbounded operator. -/
theorem bounded_right (hf : Measurable f) (hu : u ∈ BddMeasurable X)
    (hfu : f * u ∈ BddMeasurable X) (ξ : H) :
    ∃ h : μ.integral u ξ ∈ integralDomain μ f,
      pmapIntegral μ f ⟨μ.integral u ξ, h⟩ = μ.integral (f * u) ξ := by
  have hx : ξ ∈ integralDomain μ u := by
    rw [integralDomain_eq_top_of_bddMeasurable μ hu]
    exact Submodule.mem_top
  let ψ : integralDomain μ u := ⟨ξ, hx⟩
  have hy : pmapIntegral μ u ψ ∈ integralDomain μ f := by
    rw [pmapIntegral_mem_integralDomain_iff μ hf hu.1 ψ,
      integralDomain_eq_top_of_bddMeasurable μ hfu]
    exact Submodule.mem_top
  obtain ⟨hp, he⟩ := (pmapIntegral_comp μ hf hu.1).2 ψ hy
  rw [← bounded_apply μ hu ξ hx]
  exact ⟨hy, he.symm.trans (bounded_apply μ hfu ξ hp)⟩

end

variable (S : StandardSubspace H) (α : ℝ)

/-- The domain consists exactly of the square-integrable weighted vectors. -/
theorem mem_domain_iff (ξ : H) :
    ξ ∈ (operator S α).domain ↔ MemLp (weight S α) 2 ((pvm S).assoc ξ) :=
  mem_integralDomain (pvm S)

/-- A frequency cutoff of any vector is in the true operator domain. -/
theorem operator_low (n : ℕ) (ξ : H) :
    ∃ h : low S n ξ ∈ (operator S α).domain,
      operator S α ⟨low S n ξ, h⟩ = smooth S n ((α : ℂ) * Complex.I) ξ := by
  rw [← integral_cutoff, smooth_imaginary]
  exact bounded_right (pvm S) (weight_measurable S α) (cutoff_bounded S n)
    (product_bounded S α n) ξ

/-- On the domain, smoothing is precisely cutting off the output. -/
theorem smooth_on_domain (n : ℕ) (ξ : (operator S α).domain) :
    smooth S n ((α : ℂ) * Complex.I) ξ = low S n (operator S α ξ) := by
  obtain ⟨h, he⟩ := integral_apply_pmapIntegral (pvm S) (cutoff_bounded S n)
    (weight_measurable S α) ξ
  have hb : cutoff S n * weight S α ∈ BddMeasurable (spectrum ℝ (transform S)) := by
    rw [mul_comm]
    exact product_bounded S α n
  rw [smooth_imaginary, mul_comm (weight S α), ← integral_cutoff]
  exact (bounded_apply (pvm S) hb ξ h).symm.trans he.symm

/-- Strong convergence of the canonical imaginary windows characterizes
both membership in the operator domain and the value there. -/
theorem graph_iff (ξ η : H) :
    Tendsto (fun n => smooth S n ((α : ℂ) * Complex.I) ξ) atTop (𝓝 η) ↔
      ∃ h : ξ ∈ (operator S α).domain, operator S α ⟨ξ, h⟩ = η := by
  constructor
  · intro h
    choose hx he using fun n => operator_low S α n ξ
    exact (isClosed_iff_forall_tendsto.mp (closed S α))
      (fun n => ⟨low S n ξ, hx n⟩) ξ η (low_tendsto S ξ) (h.congr fun n => (he n).symm)
  · rintro ⟨hx, rfl⟩
    exact (low_tendsto S _).congr fun n => (smooth_on_domain S α n ⟨ξ, hx⟩).symm

end StressTensor.IsingIII.QuarterTurn.Spectral
end
