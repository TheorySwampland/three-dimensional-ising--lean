module

public import StressTensor.IsingIII.Generation.Product.Heat
import UniqueCFT.Conformal.Modular.Locality.Sample
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Positive heat times approximate a bounded vector in the graph of the
actual product. Conditional expectation preserves the uniform bound, and
the vacuum pair controls the squared error. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Product

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

section Ambient

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {f g : ℕ → Lp ℂ 2 ρ} {x y : Lp ℂ 2 ρ} {q : α → ℝ} {D : ℝ}

/-- A common essential bound on the inputs suffices for convergence of
a subsequence of images under an L² multiplier. -/
theorem image_limit (hf : Tendsto f atTop (𝓝 x))
    (hq : Integrable (fun ω => ‖q ω‖ ^ 2) ρ)
    (hx : ∀ᵐ ω ∂ρ, ‖x ω‖ ≤ D) (hb : ∀ n, ∀ᵐ ω ∂ρ, ‖f n ω‖ ≤ D)
    (hy : y =ᵐ[ρ] fun ω => q ω • x ω)
    (hg : ∀ n, g n =ᵐ[ρ] fun ω => q ω • f n ω) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun n => g (s n)) atTop (𝓝 y) := by
  obtain ⟨s, hs, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  refine ⟨s, hs, norm_limit ?_ (hq.mul_const ((D + D) ^ 2)) ?_⟩
  · filter_upwards [ht, hy, ae_all_iff.mpr hg] with ω h he hv
    rw [he]
    exact (h.const_smul (q ω)).congr fun n => (hv _).symm
  · intro n
    filter_upwards [hx, hb (s n), hy, hg (s n)] with ω h₁ h₂ h₃ h₄
    rw [h₄, h₃, ← smul_sub, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add h₂ h₁)) 2) (sq_nonneg _)

end Ambient

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem heat_bounded {x : GNS.space R} {D : ℝ}
    (hb : ∀ᵐ ω ∂(Probe.law μ p).toMeasure, ‖(M.identification hμ x).val ω‖ ≤ D)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂(Probe.law μ p).toMeasure, ‖(M.identification hμ ((timeHeat R).T t x)).val ω‖ ≤ D := by
  have hr : ∀ᵐ ω ∂(Probe.law μ p).toMeasure, ‖M.receiving hμ t x ω‖ ≤ D := by
    filter_upwards [Wick.Locality.sample_ae hμ t (M.identification hμ x).val,
      (Wick.Locality.tick_preserving hμ t).quasiMeasurePreserving.ae hb] with ω he h
    change ‖Wick.sampleShift hμ t (M.identification hμ x).val ω‖ ≤ D
    rw [he]
    exact h
  rw [M.project hμ ht.le]
  filter_upwards [Plane.projection_conditional (m := Coupling.globalGerm) (M.receiving hμ t x),
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := Coupling.globalGerm) hr] with ω he hb'
  rw [he]
  exact hb'

include M in
theorem multiplier_square (u v : Plane.trials) :
    Integrable (fun ω => ‖multiplier hμ u v ω‖ ^ 2) (Probe.law μ p).toMeasure := by
  obtain ⟨y, hy⟩ := heat_domain M hμ u v one_pos (GNS.vacuum R)
  have he : (timeHeat R).T 1 (GNS.vacuum R) = GNS.vacuum R :=
    heat_vacuum R Diamond.time time_future zero_le_one
  rw [he] at hy
  have hv : (M.identification hμ (GNS.vacuum R)).val =ᵐ[(Probe.law μ p).toMeasure]
      fun _ => (1 : ℂ) := by
    rw [M.identification_vacuum]
    exact vacuum_ae _ _
  refine ((Lp.memLp (M.identification hμ y).val).integrable_norm_pow (p := 2)
    (by decide)).congr ?_
  filter_upwards [hy, hv] with ω hw h₀
  change ‖(M.identification hμ y).val ω‖ ^ 2 = ‖multiplier hμ u v ω‖ ^ 2
  rw [hw, norm_smul, h₀, norm_one, mul_one]

end StressTensor.IsingIII.Generation.Product
end
