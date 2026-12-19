module

public import StressTensor.IsingIII.WardCharge.Observable.Product.Sample
public import StressTensor.Joint.Spin.Test
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
import UniqueCFT.Field.Ordered.Definition
import IsingI.Moments

/-! Every finite product of smeared magnetic fields converges in L² on
the given realization. Tests can repeat or overlap. The empty product is
included, and the change to physical units contributes once per slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Coupling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ η : FieldLaw} {z : ℝ → NormalizationFactor} {m : ℕ}

/-- Duplicate the list of tests to obtain exactly the second moment
of the product, at every mesh and in the limiting field. -/
theorem normalized_product (w : Realization ν p a μ) (f : Fin m → RealTest) :
    ∃ (u : ℕ → Lp ℝ 2 (law μ)) (v : Lp ℝ 2 μ.toMeasure),
      (∀ j, u j =ᵐ[law μ] fun ω => ∏ i, w.field j ω (f i)) ∧
      (v =ᵐ[μ.toMeasure] fun φ => ∏ i, φ (f i)) ∧ Tendsto u atTop (𝓝 (bulkMap μ v)) := by
  have hc : Continuous (fun φ : TemperedField => ∏ i, φ (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  have h := (IsingI.mixed_moments_converge ν p a μ w.limit).1 (m + m) (Fin.append f f)
  refine sample_of_second_moment w hc ?_ (UniqueCFT.field_product_memLp w.limit f) ?_
  · intro j
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    simpa only [Fin.prod_univ_add (a := m) (b := m), Fin.append_left, Fin.append_right, sq]
      using h.2.1 j
  · simpa only [mixedMoment, Fin.prod_univ_add (a := m) (b := m), Fin.append_left,
      Fin.append_right, sq] using h.2.2

/-- A single mesh-dependent scalar converts all tests simultaneously.
The change of units needs no support restriction on the probes. -/
theorem physical_product_unrestricted (w : Realization ν p a μ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η) (f : Fin m → RealTest) :
    ∃ (u : ℕ → Lp ℝ 2 (law μ)) (v : Lp ℝ 2 μ.toMeasure),
      (∀ᶠ j in atTop, u j =ᵐ[law μ] fun ω =>
        ∏ i, (z (a j) : ℝ) * rawMagnetization (a j) (w.spin j ω) (f i)) ∧
      (v =ᵐ[μ.toMeasure] fun φ => ∏ i, φ (f i)) ∧
      Tendsto u atTop (𝓝 (bulkMap μ ((Joint.probeScale η p) ^ m • v))) := by
  obtain ⟨u,v,hu,hv,ht⟩ := normalized_product w f
  let d (j : ℕ) := (z (a j) : ℝ) * normalization ν p (a j)
  have hd : Tendsto d atTop (𝓝 (Joint.probeScale η p)) :=
    (UniqueCFT.full_weak_limit_scale hl hn p).2.comp
      (tendsto_nhdsWithin_iff.mpr ⟨w.limit.1.2, Eventually.of_forall w.limit.1.1⟩)
  refine ⟨fun j => (d j) ^ m • u j, v, ?_, hv, ?_⟩
  · filter_upwards [IsingI.eventually_normalization_pos ν p w.limit.1] with j hp
    filter_upwards [hu j, Lp.coeFn_smul ((d j) ^ m) (u j)] with ω h₁ h₂
    rw [h₂, Pi.smul_apply, h₁, smul_eq_mul, ← Fin.prod_const m (d j), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      simp only [d, Realization.field, normalizedMagnetization, smul_apply, smul_eq_mul,
        mul_assoc, mul_inv_cancel_left₀ hp.ne']
  · rw [map_smul]
    exact (hd.pow m).smul ht

/-- Strong convergence in the compact magnetic family interface. -/
theorem physical_product {f : Fin m → RealTest} (w : Realization ν p a μ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η) (hf : IsCompactFamily f) :
    ∃ (u : ℕ → Lp ℝ 2 (law μ)) (v : Lp ℝ 2 μ.toMeasure),
      (∀ᶠ j in atTop, u j =ᵐ[law μ] fun ω =>
        ∏ i, (z (a j) : ℝ) * rawMagnetization (a j) (w.spin j ω) (f i)) ∧
      (v =ᵐ[μ.toMeasure] fun φ => ∏ i, φ (f i)) ∧
      Tendsto u atTop (𝓝 (bulkMap μ ((Joint.probeScale η p) ^ m • v))) := by
  have _ := hf
  exact physical_product_unrestricted w hl hn f

end StressTensor.IsingIII.WardCharge.Observable
end
