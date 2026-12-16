module

public import UniqueCFT.Conformal.Transfer.Bilateral.Mirror
import Mathlib.Tactic.Positivity

/-! Unit local probes in the continuum that have exact compact lattice
supports at every scale. Their real multiples are dense in the exterior
record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Filter Entropy Entropy.Transfer Coupling Mixing
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick
open UniqueCFT.Transfer (Samples reflectSpin cylinderSet boundedCylinder cylinder_support)
open scoped Topology

structure Probe (U : Set (Point 2)) where
  read : BoundedContinuousFunction TemperedField ℝ
  measurable : Measurable[localField U] read
  unit : ∀ ω, |read ω| ≤ 1
  localize : ∀ (ν : CriticalState) (p : NormalizationTest) (b : ℝ), 0 < b →
    ∃ T : Finset Site, (∀ i ∈ T, latticePoint b i ∈ U) ∧
      SpinLocal T (fun σ => read (normalizedMagnetization ν p b σ))

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {U : Set (Point 2)}

namespace Probe

variable (F : Probe U) (r : UniqueCFT.Transfer.Realization ν p a μ)

def value (μ : FieldLaw) := boundedSample μ.toMeasure measurable_id F.read

theorem value_ae (μ : FieldLaw) : F.value μ =ᵐ[μ.toMeasure] ⇑F.read :=
  boundedSample_ae measurable_id F.read

theorem value_mem (μ : FieldLaw) : F.value μ ∈ lpMeas ℝ ℝ (localField U) 2 μ.toMeasure :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    (F.measurable.stronglyMeasurable.aestronglyMeasurable.congr (F.value_ae μ).symm)

theorem value_bound (μ : FieldLaw) : ∀ᵐ ω ∂μ.toMeasure, |F.value μ ω| ≤ 1 := by
  filter_upwards [F.value_ae μ] with ω h
  rw [h]
  exact F.unit _

def row {ν : CriticalState} {p : NormalizationTest} (n : ℕ) (σ : SpinConfiguration) := F.read (normalizedMagnetization ν p (a n) σ)

theorem row_samples : Samples r (F.row (ν := ν) (p := p) (a := a)) (F.value μ) :=
  samples r F.read (F.value_ae μ)

def reflected : BoundedContinuousFunction TemperedField ℝ :=
  F.read.compContinuous ⟨timeMirror.sample,
    (ContinuousLinearMap.precomp ℝ timeMirror.pull :
      TemperedField →L[ℝ] TemperedField).continuous⟩

theorem reflected_ae :
    reflectLp r.limit (F.value μ) =ᵐ[μ.toMeasure] ⇑F.reflected := by
  have h := timeMirror.preserving r.limit
  exact (Lp.coeFn_compMeasurePreserving (F.value μ) h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (F.value_ae μ))

theorem reflected_samples :
    Samples r (fun n σ => F.row (ν := ν) (p := p) (a := a) n (reflectSpin σ))
      (reflectLp r.limit (F.value μ)) := by
  have he (n : ℕ) (σ : SpinConfiguration) :
      F.row (ν := ν) (p := p) (a := a) n (reflectSpin σ) =
      F.reflected (normalizedMagnetization ν p (a n) σ) := by
    rw [row,reflect_field ν p (r.limit.1.1 n)]
    rfl
  simp_rw [he]
  exact samples r F.reflected (F.reflected_ae r)

end Probe

theorem scale_probe {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ cylinderSet μ U) :
    ∃ (F : Probe U) (s : ℝ), x = s • F.value μ := by
  obtain ⟨k,f,g,C,hf,hg,hb,he⟩ := hx
  let s := |C| + 1
  have hs : 0 < s := by unfold s; positivity
  let g' := fun y => s⁻¹ * g y
  have hg' : Continuous g' := continuous_const.mul hg
  have hb' (y) : |g' y| ≤ 1 :=
    UniqueCFT.Transfer.normalize_le hs ((hb y).trans
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
  have hm : Measurable[localField U] (fun ω : TemperedField => fun i => ω (f i)) :=
    by
      let _ : MeasurableSpace TemperedField := localField U
      exact Measurable.of_eval fun i => Coupling.measurable_eval (hf i).1 (hf i).2
  let F : Probe U := {
    read := boundedCylinder f hg' hb'
    measurable := hg'.measurable.comp hm
    unit := fun _ => hb' _
    localize := fun ν p _ h => cylinder_support ν p h f hf g' }
  refine ⟨F,s,?_⟩
  apply Lp.ext
  filter_upwards [he,F.value_ae μ,Lp.coeFn_smul s (F.value μ)] with ω h₁ h₂ h₃
  rw [h₁,h₃,Pi.smul_apply,h₂,smul_eq_mul]
  exact (mul_inv_cancel_left₀ hs.ne' _).symm

end UniqueCFT.StripWindow.Interior.Bilateral
end
