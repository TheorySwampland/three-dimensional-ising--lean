module

public import UniqueCFT.Lattice.Report.Update
public import UniqueCFT.Lattice.Report.Version
public import UniqueCFT.Lattice.Report.Gain
public import UniqueCFT.Lattice.Report.Bit
import Mathlib.Tactic.Linarith

/-! Calibration from true finite observations. Work at each external
record before taking the limit. In particular, no differentiation under
an infinite product or under the limit of conditional probabilities
is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Update

open MeasureTheory Filter Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Topology

variable {I O A B : Type*} [Fintype A] [Fintype B] [MeasurableSpace A]
  [MeasurableSingletonClass A] {cell : I → O}
  (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration) (a : A)
  (U : ℝ → Update cell A B) {k : O} {s : Finset O} (y : O → B) (f : B → ℝ)

/-- Hidden law of the finite set of fine letters after specifying
the indicated coarse reports. -/
def posteriorAt (J : Finset I) (s : Finset O) (t : ℝ) : Law (↥J → A) :=
  ((Instrument.array fun i : ↥J => K i.val).law ν).observed ((U t).compile J a).law s y

/-- The measured probability when f is the indicator of a calibration bit. -/
def trial (s : Finset O) (k : O) (t : ℝ) : ℝ :=
  (Instrument.conditioned ((U t).next K a) ν s y ((U t).next K a k)).mean f

/-- Include every active input queried by this record or the target. -/
def Covers (U : ℝ → Update cell A B) (s : Finset O) (k : O) (J : Finset I) : Prop :=
  ∀ t, (U t).inputs s ⊆ J ∧ (U t).active k ⊆ J

theorem trial_eq (hk : k ∉ s) {J : Finset I} (hc : Covers U s k J) (t : ℝ) :
    trial K ν a U y f s k t = (posteriorAt K ν a U y J s t).mean
      (fun x => (((U t).compile J a).law k x).mean f) := by
  have he : Instrument.conditioned ((U t).next K a) ν s y ((U t).next K a k) =
      (posteriorAt K ν a U y J s t).bind (((U t).compile J a).law k) := by
    ext b
    exact (U t).next_conditioned K ν a a (hc t).1 hk (hc t).2 y b
  rw [trial, he, Law.bind_mean]

/-- The derivatives and their bounds are evaluated under a finite
probability vector. Only a bound on the total covariance is required. -/
def FiniteTest (s : Finset O) (k : O) (t low high err : ℝ) : Prop :=
  ∃ (J : Finset I) (D : (↥J → A) → ℝ) (S : O → (↥J → A) → ℝ),
    Covers U s k J ∧
    (∀ x, HasDerivAt (fun u => (((U u).compile J a).law k x).mean f) (D x) t) ∧
    (∀ j ∈ s, ∀ x, HasDerivAt (fun u => (((U u).compile J a).law j x).mass (y j))
      ((((U t).compile J a).law j x).mass (y j) * S j x) t) ∧
    let q := posteriorAt K ν a U y J s t
    q.mean D ∈ Icc low high ∧
    |∑ j ∈ s, q.covariance (fun x => (((U t).compile J a).law k x).mean f) (S j)| ≤ err

variable {K ν a U y f} {t low high err : ℝ}

theorem FiniteTest.derivative (h : FiniteTest K ν a U y f s k t low high err)
    (hk : k ∉ s) :
    ∃ d ∈ Icc (low - err) (high + err), HasDerivAt (trial K ν a U y f s k) d t := by
  obtain ⟨J, D, S, hc, hd, hs, hmean, hcov⟩ := h
  have he := Law.hasDerivAt_observed ((Instrument.array fun i : ↥J => K i.val).law ν) s y
    (T := fun u => ((U u).compile J a).law) (F := fun u x => (((U u).compile J a).law k x).mean f)
    hs hd
  rw [show trial K ν a U y f s k = _ from funext (trial_eq K ν a U y f hk hc)]
  refine ⟨_, ?_, he⟩
  obtain ⟨hl, hu⟩ := hmean
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hcov
  change low - err ≤ _ ∧ _ ≤ high + err
  exact ⟨by rw [sub_eq_add_neg]; exact add_le_add hl hc₁, add_le_add hu hc₂⟩

/-- Passing all finite calibration bounds to a chosen exterior table.
Convergence of the probabilities is needed only at each fixed parameter. -/
theorem gain_of_finite_tests {h : ℝ} (E : ExteriorBox k) {P : ℝ → ℝ}
    (hl : 0 < low - err) (hu : 0 < high + err)
    (htest : ∀ᶠ n in atTop, ∀ t ∈ Icc (-h) h, FiniteTest K ν a U y f (E.cells n) k t low high err)
    (hlim : ∀ t ∈ Icc (-h) h, Tendsto (fun n => trial K ν a U y f (E.cells n) k t)
      atTop (𝓝 (P t))) : GainBand P h (low - err) (high + err) :=
  GainBand.of_finite (F := fun n => trial K ν a U y f (E.cells n) k) hl hu
    (htest.mono fun n hn t ht => (hn t ht).derivative (E.avoids n)) hlim

variable [MeasurableSpace B] [MeasurableSingletonClass B] [TopologicalSpace B]
  [DiscreteTopology B]

/-- The limiting probability is taken in the unique continuous version.
It can therefore be evaluated at a predetermined, exceptional exterior. -/
theorem gain_of_screening {h : ℝ} (E : ExteriorBox k)
    (Q : ∀ t : ℝ, Instrument.Version ((U t).next K a) ν k)
    (hl : 0 < low - err) (hu : 0 < high + err)
    (htest : ∀ᶠ n in atTop, ∀ t ∈ Icc (-h) h, FiniteTest K ν a U y f (E.cells n) k t low high err)
    (hs : ∀ t ∈ Icc (-h) h, ∃ c, Instrument.Screens ((U t).next K a) ν E c) :
    GainBand (fun t => ((Q t).kernel y).mean f) h (low - err) (high + err) := by
  apply gain_of_finite_tests E hl hu htest
  intro t ht
  obtain ⟨_, hscreen⟩ := hs t ht
  obtain ⟨W, hw⟩ := hscreen.version
  rw [(Q t).unique W]
  exact tendsto_finsetSum Finset.univ fun b _ => ((hw b).tendsto_at y).mul_const (f b)

end UniqueCFT.Report.Update
end
