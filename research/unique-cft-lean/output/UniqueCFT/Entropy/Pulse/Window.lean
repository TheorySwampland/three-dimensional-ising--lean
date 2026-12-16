module

public import UniqueCFT.Entropy.Pulse.Mixed
public import UniqueCFT.Entropy.Kosaki.Finiteness

/-!
# Finiteness on a bounded cap

A separated auxiliary wedge may depend on the cap. Its finite absolute
mutual information and a finite inclusion charge on the original
untruncated test suffice, with no uniform entropy bound over the caps.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open MeasureTheory Filter Kosaki TopologicalSpace
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X Y : VonNeumannAlgebra H}

theorem FiniteInfo.advance (h : FiniteInfo Ω P X) (hΩ : ‖Ω‖ = 1)
    (hpq : P ≤ Q) (ha : Apart Q X) (hx : Approximable X)
    (hc : chargeAt Ω P Q X ≠ ⊤) : FiniteInfo Ω Q X := by
  obtain ⟨S, hs⟩ := hx
  have hh (n : ℕ) := ha.mono le_rfl (hs.subset n)
  have htest : TestSequence (fun n => resolvent Ω Q (S n)) := {
    integrable n := FiniteInfo.swap (Ω := Ω) (A := S n) (B := Q)
      ((hs.factor n).integrable hΩ (hh n).symm) hΩ (hh n).symm
    lower _ _ ht := resolvent_lower hΩ _ _ ht
    upper _ _ ht := resolvent_upper hΩ _ _ ht }
  apply htest.integrableOn_limit (C := (chargeAt Ω P Q X).toReal + mutualInfo Ω P X)
    ((integrand_continuous hΩ Q X).aestronglyMeasurable measurableSet_Ioi)
    (fun _ ht => resolvent_lower hΩ Q X ht)
    (fun _ ht => ((hs.inner Ω).resolvent_tendsto hΩ Q ht).liminf_eq.symm.le)
  refine Eventually.of_forall fun n => ?_
  have hle := change_le (hs.factor n) (hs.subset n) Ω P Q
  rw [change, ENNReal.ofReal_le_iff_le_toReal hc, sub_le_iff_le_add,
    mutual_swap hΩ (hh n).symm, mutual_swap hΩ ((hh n).symm.mono le_rfl hpq)] at hle
  exact hle.trans (add_le_add le_rfl (h.mutual_mono hΩ (hs.subset n)))

/-- A single use of the local charge bound for each fixed finite cap
suffices for the mixed-increment equality of the full rails. -/
theorem RailTail.balanced_of_window [SeparableSpace H] (w : RailTail Ω X Y)
    (v : Vacuum Ω) (hpq : P ≤ Q) (ha : Apart Q Y)
    (hp : (spatialGain Ω).test P) (hq : (spatialGain Ω).test Q)
    (cxp : ClosedOver X P) (cxq : ClosedOver X Q)
    (cyp : ClosedOver Y P) (cyq : ClosedOver Y Q)
    (hx : Approximable X) (hy : Approximable Y)
    (hc : Cyclic Y.commutant Ω) (hk : ∀ n, Cyclic (truncateRail X (w.tail n)) Ω)
    (hf : ∀ᶠ n in atTop, ∃ R : VonNeumannAlgebra H, R ≤ Q ∧
      FiniteInfo Ω R (truncateRail Y (w.tail n)) ∧ chargeAt Ω R Q Y ≠ ⊤) :
    Balanced Ω P Q X Y := by
  have h₁ (n) := v.truncate_approximable hx (w.test n) ((w.smaller n).trans w.inside)
    (hc.mono (anti w.subset)) (hk n)
  have h₂ (n) := v.truncate_approximable hy (w.test n)
    ((w.smaller n).trans (w.inside.trans w.subset)) hc
    ((hk n).mono (truncateRail_mono w.subset _))
  apply w.balanced v hpq ha hp hq cxp cxq cyp cyq h₁ h₂
  filter_upwards [hf] with n hn
  obtain ⟨R,hr,hi,he⟩ := hn
  exact hi.advance v.unit hr (ha.mono le_rfl (truncateRail_le _ _)) (h₂ n)
    (ne_top_of_le_ne_top he (chargeAt_mono _ _ _ (truncateRail_le _ _)))

end UniqueCFT.Entropy.PulseWord.Algebra
end
