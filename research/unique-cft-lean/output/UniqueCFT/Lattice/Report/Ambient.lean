module

public import UniqueCFT.Lattice.Report.QuantizePair

/-! The posterior of a local pattern agrees with the posterior
calculated in any larger ambient spin record. This identifies the
finite pairing in the Gaussian comparison with the true spin integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern cylinder readPattern measurableSet_cylinder)
open Transfer (reads_pattern)
open scoped Classical

variable {U : Type*} [Fintype U] {R s H : Finset Site} (ν : CriticalState)

theorem mean_record {f : SpinConfiguration → ℝ} (hf : Transfer.Reads R f) :
    (microscopic ν R).mean (Transfer.record f) = ∫ σ, f σ ∂ν.val.toMeasure := by
  rw [micro_mean]
  simp_rw [hf.record_eq]

namespace Instrument

variable (P : Instrument U)

theorem reads_kernel (hp : P.sites ⊆ R) : Transfer.Reads R P.kernel :=
  fun _ _ he => P.kernel_eq (fun _ hi => he _ (hp hi))

theorem bind_record (hp : P.sites ⊆ R) :
    (microscopic ν R).bind (Transfer.record P.kernel) = P.law ν.val := by
  ext u
  exact mean_record ν (f := fun σ => (P.kernel σ).mass u) ((P.locality u).mono hp)

theorem posterior_integral (u : U) (f : Pattern s → ℝ) :
    (P.law ν.val).mass u * ((microscopic ν s).posterior (P.given ν s) u).mean f =
      ∫ σ, (P.kernel σ).mass u * f (readPattern s σ) ∂ν.val.toMeasure := by
  rw [← P.bind_given ν s, Law.posterior_mean]
  have hl : Mixing.SpinLocal (P.sites ∪ s)
      (fun σ => (P.kernel σ).mass u * f (readPattern s σ)) :=
    ((P.locality u).mono Finset.subset_union_left).mul (fun σ τ h =>
      congrArg f ((reads_pattern s).mono Finset.subset_union_right σ τ h))
  rw [← sum_pattern_integrals ν s (hl.integrable ν.val)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, P.given_mass ν, ← integral_mul_const]
  apply setIntegral_congr_fun (measurableSet_cylinder x)
  exact fun _ hx => congrArg (fun z => _ * f z) (Eq.symm hx)

theorem posterior_record (hp : P.sites ⊆ R) (hs : s ⊆ R) (u : U) (f : Pattern s → ℝ) :
    ((microscopic ν R).posterior (Transfer.record P.kernel) u).mean (Transfer.record (f ∘ readPattern s)) =
      ((microscopic ν s).posterior (P.given ν s) u).mean f := by
  apply mul_left_cancel₀ ((P.law ν.val).positive u).ne'
  rw [P.posterior_integral, ← P.bind_record ν hp, Law.posterior_mean]
  exact mean_record ν (f := fun σ => (P.kernel σ).mass u * f (readPattern s σ))
    (fun σ τ h => congrArg₂ (· * ·) ((P.locality u).mono hp σ τ h)
      (congrArg f ((reads_pattern s).mono hs σ τ h)))

theorem pairing_record (hp : P.sites ⊆ R) (hs : s ⊆ R) (hh : H ⊆ R)
    (f : Pattern s → ℝ) (g : Pattern H → ℝ) :
    (microscopic ν R).pairing (Transfer.record P.kernel) (Transfer.record (f ∘ readPattern s))
        (Transfer.record (g ∘ readPattern H)) =
      ∫ σ, P.resample ν s σ f * g (readPattern H σ) ∂ν.val.toMeasure := by
  rw [Law.pairing_resample]
  simp_rw [P.posterior_record ν hp hs]
  exact mean_record ν (f := fun σ => P.resample ν s σ f * g (readPattern H σ))
    (fun σ τ h => congrArg₂ (· * ·) ((P.resample_local ν f).mono hp σ τ h)
      (congrArg g ((reads_pattern H).mono hh σ τ h)))

theorem residual_record (hp : P.sites ⊆ R) (hs : s ⊆ R) (hh : H ⊆ R)
    (f : Pattern s → ℝ) (g : Pattern H → ℝ) :
    (∫ σ, (f (readPattern s σ) - P.resample ν s σ f) * g (readPattern H σ)
        ∂ν.val.toMeasure) =
      (∑ x : Pattern R, Transfer.atom ν R x * Transfer.record (f ∘ readPattern s) x *
        Transfer.record (g ∘ readPattern H) x) -
      (microscopic ν R).pairing (Transfer.record P.kernel) (Transfer.record (f ∘ readPattern s))
        (Transfer.record (g ∘ readPattern H)) := by
  have hf : Mixing.SpinLocal R (f ∘ readPattern s) :=
    fun σ τ h => congrArg f ((reads_pattern s).mono hs σ τ h)
  have hg : Mixing.SpinLocal R (g ∘ readPattern H) :=
    fun σ τ h => congrArg g ((reads_pattern H).mono hh σ τ h)
  have hi : Integrable (fun σ => f (readPattern s σ) * g (readPattern H σ))
      ν.val.toMeasure := (hf.mul hg).integrable _
  have hj : Integrable (fun σ => P.resample ν s σ f * g (readPattern H σ))
      ν.val.toMeasure := (((P.resample_local ν f).mono hp).mul hg).integrable _
  simp_rw [sub_mul]
  rw [integral_sub hi hj, P.pairing_record ν hp hs hh,
    ← mean_record ν (R := R) (f := fun σ => f (readPattern s σ) * g (readPattern H σ))
      (hf.mul hg)]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)

end Instrument
end UniqueCFT.Report
end
