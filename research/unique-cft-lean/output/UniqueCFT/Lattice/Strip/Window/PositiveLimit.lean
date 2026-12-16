module

public import UniqueCFT.Lattice.Strip.Window.Likelihood
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Real.Sqrt

/-! Products and quotients of likelihoods on the original coupled
samples. Strict positivity is only required at the limiting sample,
where it holds almost everywhere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))

omit [DecidableEq ι] in
theorem measurable_mass (S : Finset ι) : Measurable (mass ν S) := by
  have hr : Measurable (readPattern S) := Measurable.of_eval fun i => measurable_pi_apply i.val
  exact (measurable_of_finite (fun p : Pattern S => weight ν p)).comp hr

theorem measurable_given (S E : Finset ι) : Measurable (given ν S E) :=
  (measurable_mass ν _).div (measurable_mass ν _)

theorem measurable_ratio (S E F : Finset ι) : Measurable (ratio ν S E F) :=
  (measurable_given ν _ _).div (measurable_given ν _ _)

theorem measurable_kernel (A B : Finset ι) : Measurable (kernel ν A B) := by
  rw [show kernel ν A B =
    fun x => mass ν (A ∪ B) x / (mass ν A x * mass ν B x) from funext (kernel_eq ν A B)]
  exact (measurable_mass ν _).div ((measurable_mass ν _).mul (measurable_mass ν _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {u v : Ω → ℝ}

/-- A limit on the same sample space, with no change to the law. -/
def PositiveLimit (μ : Measure Ω) (f : ℕ → Ω → ℝ) : Prop :=
  ∃ k : Ω → ℝ, TendstoInMeasure μ f atTop k ∧ ∀ᵐ ω ∂μ, 0 < k ω

theorem PositiveLimit.congr (hf : PositiveLimit μ f)
    (h : ∀ᶠ n in atTop, f n =ᵐ[μ] g n) : PositiveLimit μ g := by
  obtain ⟨k, hk, hp⟩ := hf
  exact ⟨k, hk.congr' h EventuallyEq.rfl, hp⟩

variable [IsFiniteMeasure μ]

theorem binary_in_measure (F : ℝ → ℝ → ℝ)
    (hf : TendstoInMeasure μ f atTop u) (hg : TendstoInMeasure μ g atTop v)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => F (f n ω) (g n ω)) μ)
    (ht : ∀ᵐ ω ∂μ, ∀ a b : ℕ → ℝ, Tendsto a atTop (𝓝 (u ω)) →
      Tendsto b atTop (𝓝 (v ω)) → Tendsto (fun n => F (a n) (b n)) atTop (𝓝 (F (u ω) (v ω)))) :
    TendstoInMeasure μ (fun n ω => F (f n ω) (g n ω)) atTop (fun ω => F (u ω) (v ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro k hk
  obtain ⟨φ, hφ, hu⟩ := (hf.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hv⟩ := (hg.comp (hk.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hu, hv, ht] with ω h₁ h₂ h₃
  exact h₃ _ _ (h₁.comp hψ.tendsto_atTop) h₂

theorem PositiveLimit.mul (hf : PositiveLimit μ f) (hg : PositiveLimit μ g)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => f n ω * g n ω) μ) :
    PositiveLimit μ (fun n ω => f n ω * g n ω) := by
  obtain ⟨u, hu, hu'⟩ := hf
  obtain ⟨v, hv, hv'⟩ := hg
  exact ⟨_, binary_in_measure (· * ·) hu hv hm (.of_forall fun _ _ _ ha hb => ha.mul hb),
    (hu'.and hv').mono fun _ h => mul_pos h.1 h.2⟩

theorem PositiveLimit.div (hf : PositiveLimit μ f) (hg : PositiveLimit μ g)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => f n ω / g n ω) μ) :
    PositiveLimit μ (fun n ω => f n ω / g n ω) := by
  obtain ⟨u, hu, hu'⟩ := hf
  obtain ⟨v, hv, hv'⟩ := hg
  exact ⟨_, binary_in_measure (· / ·) hu hv hm
    (hv'.mono fun _ h _ _ ha hb => ha.div hb h.ne'),
    (hu'.and hv').mono fun _ h => div_pos h.1 h.2⟩

theorem correction_limit (hf : TendstoInMeasure μ f atTop u) (hg : TendstoInMeasure μ g atTop v)
    (hu : ∀ᵐ ω ∂μ, 0 < u ω) (hv : ∀ᵐ ω ∂μ, 0 < v ω)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => Real.sqrt ((f n ω)⁻¹ * (g n ω)⁻¹)) μ) :
    TendstoInMeasure μ (fun n ω => Real.sqrt ((f n ω)⁻¹ * (g n ω)⁻¹)) atTop
      (fun ω => Real.sqrt ((u ω)⁻¹ * (v ω)⁻¹)) :=
  binary_in_measure (fun x y => Real.sqrt (x⁻¹ * y⁻¹)) hf hg hm
    ((hu.and hv).mono fun _ h _ _ ha hb =>
      ((ha.inv₀ h.1.ne').mul (hb.inv₀ h.2.ne')).sqrt)

end Likelihood

end UniqueCFT.StripWindow
end
