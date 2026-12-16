module

public import UniqueCFT.Lattice.Report.Marginal
import Mathlib.Tactic.Linarith

/-! Finite table selection for the actual spin law. No comparison of
microscopic patterns at different resolutions enters these estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open QFTModel.Ising3D
open Entropy (Pattern)
open scoped Classical

variable {A B U V : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  (ν : CriticalState) {s t s' : Finset Site}
  (T : Pattern s → Law A) (S : Pattern t → Law B) (P : Instrument U) (Q : Instrument V)

def observedRow (ν : CriticalState) (F : Instrument A) (G : Instrument B)
    (P : Instrument U) (Q : Instrument V) : A → ℝ :=
  row ((F.together P).law ν.val) ((G.together Q).law ν.val)
    (observedDensity ν F G) (observedDensity ν P Q)

theorem observedRow_nonneg (F : Instrument A) (G : Instrument B) (a : A) :
    0 ≤ observedRow ν F G P Q a := row_nonneg _ _ _ _ _

/-- The error paid by the entire table uses the two microscopic shell
estimates and the upper bound on the older microscopic density. -/
theorem sum_observedRow_le (hs : P.sites ⊆ s') {C δ : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z, |Report.kernel ν s t z| ≤ C)
    (hδ : marginalError ν P s t + marginalError ν Q t s' ≤ δ) :
    ∑ a, observedRow ν (onPattern T) (onPattern S) P Q a ≤
      observedEnergy ν P Q - observedEnergy ν (onPattern T) (onPattern S) + 2 * C * δ := by
  have h := sum_row_le (microscopic ν s) (microscopic ν t) T S
    (P.given ν s) (Q.given ν t) (observedDensity ν (onPattern T) (onPattern S))
    (observedDensity ν P Q) (Report.kernel ν s t) (observed_onPattern ν T S)
    hC (observed_onPattern_le ν T S hbound)
    ((marginal_reconstruction ν P Q hs s t).trans hδ)
  rw [joint_given, joint_given, bind_given, bind_given, ← law_onPattern, ← law_onPattern] at h
  exact h

/-- The true distance to the label's conditional kernel, before repair. -/
theorem observedRow_loss (hs : P.sites ⊆ s') {δ : ℝ}
    (hδ : marginalError ν P s t + marginalError ν Q t s' ≤ δ) (a : A) :
    ((onPattern T).law ν.val).mass a *
        loss (microscopic ν s) (microscopic ν t) T (Report.kernel ν s t) a ≤
      2 * δ + 2 * Real.sqrt (((onPattern T).law ν.val).mass a *
        observedRow ν (onPattern T) (onPattern S) P Q a) := by
  have h := loss_bound (microscopic ν s) (microscopic ν t) T S
    (P.given ν s) (Q.given ν t) (observedDensity ν (onPattern T) (onPattern S))
    (observedDensity ν P Q) (Report.kernel ν s t)
    ((marginal_reconstruction ν P Q hs s t).trans hδ) a
  rw [joint_given, joint_given, ← law_onPattern] at h
  exact h

/-- The repair is constant across all resolutions. The inequality holds
for every retained letter separately, including the rare ones. -/
theorem repaired_loss (hs : P.sites ⊆ s') (r : Repair A) {ρ δ : ℝ} (hρ : 0 < ρ)
    (ha : r.Accepts ((onPattern T).law ν.val) ρ)
    (hrow : ∀ b ∈ r.keep, observedRow ν (onPattern T) (onPattern S) P Q b ≤
      2 * ρ ^ 2 * ((onPattern T).law ν.val).mass b)
    (hdef : marginalError ν P s t + marginalError ν Q t s' ≤ δ)
    (hδ : ∀ b ∈ r.keep, δ ≤ ρ * ((onPattern T).law ν.val).mass b / 4)
    (b : ↥r.keep) :
    loss (microscopic ν s) (microscopic ν t) (fun x => r.apply (T x))
      (Report.kernel ν s t) b ≤ 8 * ρ := by
  have hgood := retained_loss (((onPattern T).law ν.val).positive b.val)
    hρ (hδ b.val b.property) (hrow b.val b.property)
    (observedRow_loss ν T S P Q hs hdef b.val)
  rw [law_onPattern] at ha
  exact (r.loss_bound _ _ T (stochastic_kernel ν s t) hρ.le ha b).trans (by linarith only [hgood])

end UniqueCFT.Report.Instrument
end
