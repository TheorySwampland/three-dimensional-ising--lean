module

public import UniqueCFT.Lattice.Report.Collar.Trace
import Mathlib.Tactic.Linarith

/-! Two evaluations of a varying unit test become indistinguishable
when the magnetic signals converge. No limit of the tests is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

open Entropy.Transfer (Draw density integral_test row_pair col_pair)
open Filter
open scoped RealInnerProductSpace Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState} {Z : Copies μ ν} {S T : ℕ → Finset Site}
    {E F : Type*} {s : ℕ → SpinConfiguration → E} {t : ℕ → SpinConfiguration → F}

section

variable [TopologicalSpace E] [TopologicalSpace F]

/-- Only three copies of the signals enter the argument. -/
structure Tracks (Z : Copies μ ν) (S T : ℕ → Finset Site)
    (s : ℕ → SpinConfiguration → E) (t : ℕ → SpinConfiguration → F) : Prop where
  support : ∀ᶠ n in atTop, UniqueCFT.Transfer.Reads (S n) (s n) ∧
    UniqueCFT.Transfer.Reads (T n) (t n)
  first : ∀ᵐ ω ∂μ, ∃ x, Tendsto (fun n => s n (Z.sample n ω).1) atTop (𝓝 x)
  joint : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun n => t n (Z.sample n ω).1) atTop (𝓝 y)
  independent : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun n => t n (Z.sample n ω).2) atTop (𝓝 y)

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

/-- A modulus common to all lattice scales at one prescribed accuracy. -/
structure Regular (g : E → F → ℝ) : Prop where
  bound : ∀ x y, |g x y| ≤ 1
  shift : ∀ x x' y y', |g x y - g x' y'| ≤ shiftDistance x x' + shiftDistance y y'

variable {a b : ℕ → ℕ} {g : ℕ → E → F → ℝ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hg : ∀ᶠ n in atTop, Regular (g n))

include hg in
private lemma varying_difference {u v : ℕ → E} {w z : ℕ → F} {x : E} {y : F}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 x))
    (hw : Tendsto w atTop (𝓝 y)) (hz : Tendsto z atTop (𝓝 y)) :
    Tendsto (fun n => g n (u n) (w n) - g n (v n) (z n)) atTop (𝓝 0) := by
  have h := ((shiftDistance_tendsto hu).add (shiftDistance_tendsto hw)).add
    ((shiftDistance_tendsto hv).add (shiftDistance_tendsto hz))
  simp only [zero_add] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [hg] with n hn
  refine (abs_sub_le _ (g n x y) _).trans (add_le_add (hn.shift _ _ _ _) ?_)
  rw [abs_sub_comm]
  exact hn.shift _ _ _ _

include ha hb hg in
omit [IsProbabilityMeasure μ] in
theorem Tracks.evaluate_difference (h : Tracks Z S T s t)
    (j : SpinConfiguration × SpinConfiguration → SpinConfiguration)
    (ht : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun n => t n (j (Z.sample n ω))) atTop (𝓝 y)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => evaluate Z S T s t j (a n) (g n) ω -
      evaluate Z S T s t j (b n) (g n) ω) atTop (𝓝 0) := by
  filter_upwards [h.first, ht] with ω hw hk
  obtain ⟨x, hx⟩ := hw
  obtain ⟨y, hy⟩ := hk
  apply (varying_difference hg (hx.comp ha) (hx.comp hb) (hy.comp ha) (hy.comp hb)).congr'
  filter_upwards [ha.eventually h.support, hb.eventually h.support] with n hu hv
  simp only [evaluate, readingAt, hu.1.record_eq, hu.2.record_eq, hv.1.record_eq,
    hv.2.record_eq, Function.comp_apply]

end UniqueCFT.Report.Collar
end
