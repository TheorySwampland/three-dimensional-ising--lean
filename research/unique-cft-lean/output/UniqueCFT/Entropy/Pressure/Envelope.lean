module

public import UniqueCFT.Geometry.Wedge.Net
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# First variation over a common set of purifications

A direction is a bounded continuous nonnegative profile. The vectors
realizing the prescribed state depend only on the initial cut. Enlargement
of that set gives monotonicity in the cut. Additive energy on each vector
gives the lower half of additivity of the first variation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Set Filter Topology
open scoped ENNReal

structure Direction (f : Profile) : Prop where
  nonneg : 0 ≤ f
  continuous : Continuous f
  bounded : ∃ M, ∀ x, f x ≤ M

variable {f g h : Profile}

theorem Direction.zero : Direction 0 := ⟨le_rfl, continuous_zero, ⟨0, fun _ => le_rfl⟩⟩

theorem Direction.one : Direction 1 := ⟨fun _ => zero_le_one, continuous_const,
  ⟨1, fun _ => le_rfl⟩⟩

theorem Direction.add (hf : Direction f) (hg : Direction g) : Direction (f+g) := by
  obtain ⟨A, hA⟩ := hf.bounded
  obtain ⟨B, hB⟩ := hg.bounded
  exact ⟨add_nonneg hf.nonneg hg.nonneg, hf.continuous.add hg.continuous,
    ⟨A+B, fun x => add_le_add (hA x) (hB x)⟩⟩

theorem Direction.scale (hf : Direction f) {a : ℝ} (ha : 0 ≤ a) : Direction (a • f) := by
  obtain ⟨A, hA⟩ := hf.bounded
  exact ⟨fun x => mul_nonneg ha (hf.nonneg x), continuous_const.mul hf.continuous,
    ⟨a*A, fun x => mul_le_mul_of_nonneg_left (hA x) ha⟩⟩

theorem Direction.le_scale (hf : Direction f) {s t : ℝ} (hst : s ≤ t) : s • f ≤ t • f :=
  fun x => mul_le_mul_of_nonneg_right hst (hf.nonneg x)

theorem Direction.allowed (hf : Direction f) : Allowed f := by
  obtain ⟨A,hA⟩ := hf.bounded
  exact Allowed.bounded (k := 0) (M := A) (fun x => ⟨hf.nonneg x, hA x⟩)

theorem Direction.abs_le (hf : Direction f) : ∃ A, ∀ x, |f x| ≤ A := by
  obtain ⟨A,hA⟩ := hf.bounded
  exact ⟨A, fun x => (abs_of_nonneg (hf.nonneg x)).trans_le (hA x)⟩

variable {E : Type*}

def envelope (cover : Profile → Set E) (energy : Profile → E → ℝ≥0∞) (g f : Profile) : ℝ≥0∞ :=
  ⨅ x ∈ cover g, energy f x

theorem envelope_antitone {cover : Profile → Set E} {energy : Profile → E → ℝ≥0∞}
    (hi : cover g ⊆ cover h) (f : Profile) :
    envelope cover energy h f ≤ envelope cover energy g f :=
  le_iInf fun x => le_iInf fun hx => iInf₂_le x (hi hx)

theorem envelope_superadd {cover : Profile → Set E} {energy : Profile → E → ℝ≥0∞}
    (he : ∀ x ∈ cover g, energy (f+h) x = energy f x + energy h x) :
    envelope cover energy g f + envelope cover energy g h ≤ envelope cover energy g (f+h) := by
  apply le_iInf
  intro x
  apply le_iInf
  intro hx
  rw [he x hx]
  exact add_le_add (iInf₂_le x hx) (iInf₂_le x hx)

def secantRate (J : Profile → ℝ) (g f : Profile) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((J g - J (g + s • f)) / s)

/-- A fixed detector. The first variation may be infinite at a boundary. -/
structure Variation (J : Profile → ℝ) (p : Profile → Profile → ℝ≥0∞) : Prop where
  anti : ∀ {g h}, Direction g → Direction h → g ≤ h → J h ≤ J g
  continuous : ∀ {g f}, Direction g → Direction f →
    ContinuousOn (fun s : ℝ => J (g + s • f)) (Ici 0)
  limit : ∀ {g f}, Direction g → Direction f →
    Tendsto (secantRate J g f) (𝓝[>] 0) (𝓝 (p g f))
  nested : ∀ {g h f}, Direction g → Direction h → Direction f → g ≤ h → p h f ≤ p g f

theorem variation_of_envelope {J : Profile → ℝ} {cover : Profile → Set E}
    {energy : Profile → E → ℝ≥0∞}
    (ha : ∀ {g h}, Direction g → Direction h → g ≤ h → J h ≤ J g)
    (hc : ∀ {g f}, Direction g → Direction f →
      ContinuousOn (fun s : ℝ => J (g + s • f)) (Ici 0))
    (hl : ∀ {g f}, Direction g → Direction f →
      Tendsto (secantRate J g f) (𝓝[>] 0) (𝓝 (envelope cover energy g f)))
    (hi : ∀ {g h}, Direction g → Direction h → g ≤ h → cover g ⊆ cover h) :
    Variation J (envelope cover energy) :=
  ⟨ha, hc, hl, fun hg hh _ h => envelope_antitone (hi hg hh h) _⟩

end UniqueCFT.Entropy.Pressure
end
