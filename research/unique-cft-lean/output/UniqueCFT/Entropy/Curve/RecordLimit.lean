module

public import UniqueCFT.Entropy.Curve.RecordApprox
public import UniqueCFT.Entropy.Pulse.Hull
public import UniqueCFT.Entropy.Pulse.Increment
import Mathlib.Tactic.Linarith

/-! For a classical left record the four separated mutual informations
cancel to the charge measured on the left quantum algebra. Only this
quantum algebra requires approximation by factors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter TopologicalSpace
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {Ω : H} {E F A P Q : VonNeumannAlgebra H}

theorem record_chain_limit (hΩ : ‖Ω‖ = 1) (hF : Factor F)
    (he : Apart E E) (ha : Apart F E) (hd : Apart (join E F) Q)
    (hf : FiniteInfo Ω (join E F) Q)
    (hc : ∀ {R}, FiniteRecord R → Apart F R → Apart (join R F) Q →
      mutualInfo Ω (join R F) Q =
        mutualInfo Ω R Q + mutualInfo Ω F (join Q R) - mutualInfo Ω F R) :
    mutualInfo Ω (join E F) Q =
      mutualInfo Ω E Q + mutualInfo Ω F (join Q E) - mutualInfo Ω F E := by
  obtain ⟨R,hr,hm,hh⟩ := finite_record_approx he
  have hi := limitHull.inner hh hm Ω
  have hi' := limitHull.inner (limitHull.adjoin hh F)
    (fun i => join_mono (hm i) le_rfl) Ω
  have hj : Inner Ω (fun i => join Q (R i)) (join Q E) :=
    inner_of_generators Ω (fun i => join_mono le_rfl (hm i))
      (fun _ h => Approx.constant (fun _ => le_join_left _ _ h))
      (fun x hx => (limitHull.approx hh x hx).mono (fun _ => le_join_right _ _))
  have h₁ := hf.tendsto_inner_left hΩ hd hi'
  have h₂ := (hf.mono hΩ (le_join_left _ _) le_rfl).tendsto_inner_left hΩ
    (hd.mono (le_join_left _ _) le_rfl) hi
  have h₃ := hj.mutual_tendsto hΩ hF ((hd.mono (le_join_right _ _) le_rfl).join_right ha)
  have h₄ := hi.mutual_tendsto hΩ hF ha
  apply tendsto_nhds_unique_of_eventuallyEq h₁ ((h₂.add h₃).sub h₄)
  exact Eventually.of_forall fun n =>
    hc (hr n) (ha.mono le_rfl (hm n)) (hd.mono (join_mono (hm n) le_rfl) le_rfl)

theorem record_charge_limit (v : Vacuum Ω) (he : Apart E E) (ha : Approximable A)
    (hae : Apart A E) (hpq : P ≤ Q) (hd : Apart (join E A) Q)
    (hf : FiniteInfo Ω (join E A) Q)
    (hc : ∀ {F R T : VonNeumannAlgebra H}, Factor F → FiniteRecord R →
      Apart F R → Apart (join R F) T →
      mutualInfo Ω (join R F) T =
        mutualInfo Ω R T + mutualInfo Ω F (join T R) - mutualInfo Ω F R) :
    ENNReal.ofReal (mutualInfo Ω (join E A) Q - mutualInfo Ω (join E A) P -
      mutualInfo Ω E Q + mutualInfo Ω E P) =
      chargeAt Ω (join P E) (join Q E) A := by
  obtain ⟨S,hs⟩ := ha
  have hi := hs.adjoin E Ω
  have h₁ := hf.tendsto_inner_left v.unit hd hi
  have h₂ := (hf.mono v.unit le_rfl hpq).tendsto_inner_left v.unit (hd.mono le_rfl hpq) hi
  have ht := Transfers.tendsto (v.recovery.single hs) hs (join_mono hpq (le_refl E))
    ((hd.symm.mono le_rfl (le_join_right _ _)).join_left hae.symm)
  refine tendsto_nhds_unique_of_eventuallyEq
    (ENNReal.tendsto_ofReal (((h₁.sub h₂).sub_const _).add_const _)) ht ?_
  filter_upwards with n
  have hs' := join_mono (le_refl E) (hs.subset n)
  have hq := record_chain_limit v.unit (hs.factor n) he (hae.mono (hs.subset n) le_rfl)
    (hd.mono hs' le_rfl) (hf.mono v.unit hs' le_rfl) (hc (hs.factor n))
  have hp := record_chain_limit v.unit (hs.factor n) he (hae.mono (hs.subset n) le_rfl)
    (hd.mono hs' hpq) (hf.mono v.unit hs' hpq) (hc (hs.factor n))
  unfold change
  apply congrArg ENNReal.ofReal
  linarith only [hq,hp]

end UniqueCFT.Entropy.PulseWord.Algebra
end
