module

public import UniqueCFT.Lattice.Transfer.Exponential
public import UniqueCFT.Lattice.Even.Cosine
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! On the same coupling, an admissible grid observation has the magnetic
field evaluation as its limit. The logarithm recovers the field from the
already coupled exponentials, and the grid error vanishes in L². -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Sampling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {R : ℝ} {f : RealTest}

theorem field_limit (w : Realization ν p a μ) (hf : HasCompactSupport ⇑f) :
    TendstoInMeasure (Coupling.law μ) (fun n ω => w.field n ω f) atTop (fun ω => ω.1 f) := by
  obtain ⟨u, v, hu, hv, ht⟩ := w.exp_limit f hf
  have he : bulkMap μ v =ᵐ[Coupling.law μ] fun ω => Real.exp (ω.1 f) :=
    (Lp.coeFn_compMeasurePreserving v (Coupling.limit_law μ)).trans
      ((Coupling.limit_law μ).quasiMeasurePreserving.ae_eq_comp hv)
  have hx := ((tendstoInMeasure_of_tendsto_Lp ht).congr_left hu).congr_right he
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    ((continuous_eval_const f).measurable.comp (w.measurable_field n)).aestronglyMeasurable)).mpr ?_
  intro s hs
  obtain ⟨t, ht', hy⟩ := (hx.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨t, ht', hy.mono fun ω h => ?_⟩
  simpa only [Function.comp_apply, Real.log_exp] using h.log (Real.exp_pos _).ne'

theorem grid_error (w : Realization ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (a n)) (hR : 0 < R) (hf : HasCompactSupport ⇑f)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    TendstoInMeasure (Coupling.law μ)
      (fun n ω => readout ν p (P n) R f (w.spin n ω) - w.field n ω f)
      atTop (fun _ => 0) := by
  let e (n : ℕ) (σ : SpinConfiguration) :=
    readout ν p (P n) R f σ - normalizedMagnetization ν p (a n) σ f
  have hm (n : ℕ) : MemLp (e n) 2 ν.val.toMeasure :=
    (readout_memLp ν p (P n) R f).sub (normalized_memLp ν p (w.limit.1.1 n) f)
  let X (n : ℕ) := (hm n).toLp (e n)
  let U (n : ℕ) := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ (w.measure n)
  have he (n : ℕ) : ‖U n (X n)‖ ^ 2 = ∫ σ, e n σ ^ 2 ∂ν.val.toMeasure := by
    rw [(U n).norm_map]
    exact Coupling.norm_sq_eq (hm n).coeFn_toLp
  have ht : Tendsto (fun n => U n (X n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht' : Tendsto (fun n => ‖U n (X n)‖ ^ 2) atTop (𝓝 0) :=
      (tendsto_readout_sq_error (ν := ν) w.limit hK P hR hf hs).congr fun n => (he n).symm
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht'.sqrt
  refine (tendstoInMeasure_of_tendsto_Lp ht).congr ?_ (Lp.coeFn_zero ℝ 2 _)
  intro n
  exact (Lp.coeFn_compMeasurePreserving (X n) (w.measure n)).trans
    ((w.measure n).quasiMeasurePreserving.ae_eq_comp (hm n).coeFn_toLp)

theorem readout_limit (w : Realization ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (a n)) (hR : 0 < R) {f : RealTest} (hf : HasCompactSupport ⇑f)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    TendstoInMeasure (Coupling.law μ) (fun n ω => readout ν p (P n) R f (w.spin n ω))
      atTop (fun ω => ω.1 f) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    ((measurable_readout ν p (P n) R f.continuous.measurable).comp
      (w.measure n).measurable).aestronglyMeasurable)).mpr ?_
  intro s hs'
  obtain ⟨t, ht, hx⟩ := ((field_limit w hf).comp hs'.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨u, hu, hy⟩ := ((grid_error w hK P hR hf hs).comp
    (hs'.comp ht).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨t ∘ u, ht.comp hu, ?_⟩
  filter_upwards [hx, hy] with ω h₁ h₂
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    h₂.add (h₁.comp hu.tendsto_atTop)

end StressTensor.Route
end
