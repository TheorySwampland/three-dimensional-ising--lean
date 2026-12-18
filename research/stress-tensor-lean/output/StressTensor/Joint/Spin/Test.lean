module

public import StressTensor.Joint.Data
public import UniqueCFT.Limit.Unit
import UniqueCFT.Lattice.Signed.CombinationLimit
import IsingI.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Strong convergence of a compact magnetic reading in the prescribed
field unit on every variance-normalized realization. The limiting field
uses its own probability law, and its unit is recovered on the sample. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ η : FieldLaw} {z : ℝ → NormalizationFactor} {f : RealTest}

private theorem dist_le_sinh (x y : ℝ) : ‖x - y‖ ≤ ‖Real.sinh x - Real.sinh y‖ := by
  have hm : Monotone (fun r => Real.sinh r - r) := by
    refine monotone_of_deriv_nonneg (Real.differentiable_sinh.sub differentiable_id) fun r => ?_
    have hd : HasDerivAt (fun t => Real.sinh t - t) (Real.cosh r - 1) r :=
      (Real.hasDerivAt_sinh r).sub (hasDerivAt_id' r)
    rw [hd.deriv]
    exact sub_nonneg.mpr (Real.one_le_cosh r)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor
  · have h := neg_le_abs (Real.sinh x - Real.sinh y)
    have h' := abs_nonneg (Real.sinh x - Real.sinh y)
    rcases le_total x y with hxy | hxy
    · linarith only [hm hxy, h]
    · linarith only [hxy, h']
  · have h := le_abs_self (Real.sinh x - Real.sinh y)
    have h' := abs_nonneg (Real.sinh x - Real.sinh y)
    rcases le_total y x with hxy | hxy
    · linarith only [hm hxy, h]
    · linarith only [hxy, h']

private theorem mem_of_sinh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {u : Lp ℝ 2 P} (hm : Measurable X)
    (hu : u =ᵐ[P] fun ω => Real.sinh (X ω)) : MemLp X 2 P := by
  refine (Lp.memLp u).norm.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hu] with ω h
  rw [h]
  simpa only [Real.sinh_zero, sub_zero] using dist_le_sinh (X ω) 0

theorem probe_limit (w : Realization ν p a η) (hf : HasCompactSupport ⇑f) :
    ∃ (u : ℕ → Lp ℝ 2 (law η)) (v : Lp ℝ 2 η.toMeasure),
      (∀ n, u n =ᵐ[law η] fun ω => w.field n ω f) ∧
      (v =ᵐ[η.toMeasure] fun φ => φ f) ∧ Tendsto u atTop (𝓝 (bulkMap η v)) := by
  obtain ⟨s,t,hs,ht,hlim⟩ := w.sinh_limit f hf
  have hm : Measurable (fun φ : TemperedField => φ f) := (continuous_eval_const f).measurable
  have hx (n : ℕ) : MemLp (fun ω => w.field n ω f) 2 (law η) :=
    mem_of_sinh (hm.comp (w.measurable_field n)) (hs n)
  have hy : MemLp (fun φ : TemperedField => φ f) 2 η.toMeasure := mem_of_sinh hm ht
  let u n := (hx n).toLp _
  let v := hy.toLp _
  have hu (n : ℕ) : u n =ᵐ[law η] fun ω => w.field n ω f := (hx n).coeFn_toLp
  have hv : v =ᵐ[η.toMeasure] fun φ => φ f := hy.coeFn_toLp
  have hv' : bulkMap η v =ᵐ[law η] fun ω => ω.1 f :=
    (Lp.coeFn_compMeasurePreserving v (limit_law η)).trans
      ((limit_law η).quasiMeasurePreserving.ae_eq_comp hv)
  have ht' : bulkMap η t =ᵐ[law η] fun ω => Real.sinh (ω.1 f) :=
    (Lp.coeFn_compMeasurePreserving t (limit_law η)).trans
      ((limit_law η).quasiMeasurePreserving.ae_eq_comp ht)
  refine ⟨u,v,hu,hv,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (u n) (bulkMap η v), Lp.coeFn_sub (s n) (bulkMap η t),
    hu n, hv', hs n, ht'] with ω h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄, h₅, h₆]
  exact dist_le_sinh _ _

/-- Continuum scale from a single variance probe. -/
def probeScale (μ : FieldLaw) (p : NormalizationTest) : ℝ :=
  Real.sqrt (∫ φ : TemperedField, (φ p.test) ^ 2 ∂μ.toMeasure)

theorem physical_limit (w : Realization ν p a η)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hf : HasCompactSupport ⇑f) :
    ∃ (u : ℕ → Lp ℝ 2 (law η)) (v : Lp ℝ 2 η.toMeasure),
      (∀ᶠ n in atTop, u n =ᵐ[law η] fun ω =>
        (z (a n) : ℝ) * rawMagnetization (a n) (w.spin n ω) f) ∧
      (v =ᵐ[η.toMeasure] fun φ => probeScale μ p * φ f) ∧
      Tendsto u atTop (𝓝 (bulkMap η v)) := by
  obtain ⟨u, v, hu, hv, ht⟩ := probe_limit w hf
  let d (n : ℕ) := (z (a n) : ℝ) * normalization ν p (a n)
  have hd : Tendsto d atTop (𝓝 (probeScale μ p)) :=
    (UniqueCFT.full_weak_limit_scale hl hn p).2.comp
      (tendsto_nhdsWithin_iff.mpr ⟨w.limit.1.2, Eventually.of_forall w.limit.1.1⟩)
  refine ⟨fun n => d n • u n, probeScale μ p • v, ?_, ?_, ?_⟩
  · filter_upwards [IsingI.eventually_normalization_pos ν p w.limit.1] with n hp
    filter_upwards [hu n, Lp.coeFn_smul (d n) (u n)] with ω h₁ h₂
    rw [h₂, Pi.smul_apply, h₁]
    simp only [d, Realization.field, normalizedMagnetization, smul_apply, smul_eq_mul,
      mul_assoc, mul_inv_cancel_left₀ hp.ne']
  · filter_upwards [hv, Lp.coeFn_smul (probeScale μ p) v] with φ h₁ h₂
    rw [h₂, Pi.smul_apply, h₁, smul_eq_mul]
  rw [map_smul]
  exact hd.smul ht

end StressTensor.Joint
end
