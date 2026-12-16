module

public import UniqueCFT.Entropy.Pulse.Hull
public import UniqueCFT.Entropy.Pulse.Charge

/-! At a fixed finite charge, an enlargement whose commutant
recovers the original exterior costs asymptotically nothing.
For each matrix detector on the other wing, recover the remaining
charge after the enlargement before taking the detector limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {Ω : H} {A P T X : VonNeumannAlgebra H}
    {Q : ℕ → VonNeumannAlgebra H}

theorem limitHull.right_information
    (h : P.commutant ≤ limitHull (fun n => (Q n).commutant)) (hΩ : ‖Ω‖ = 1)
    (hp : ∀ n, P ≤ Q n) (hq : ∀ n, Q n ≤ T) (hf : Factor A) (ha : Apart A T) :
    Tendsto (fun n => mutualInfo Ω A (Q n)) atTop (𝓝 (mutualInfo Ω A P)) := by
  have ha' : A ≤ P.commutant := ha.mono le_rfl ((hp 0).trans (hq 0))
  have ht := limitHull.mutual_commutant h hΩ (fun n => anti (hp n)) hf ha'
    (Eventually.of_forall fun n => ha.mono le_rfl (hq n))
  simpa only [VonNeumannAlgebra.commutant_commutant] using ht

theorem Vacuum.shrinking_charge (v : Vacuum Ω)
    (hp : ∀ n, P ≤ Q n) (hq : ∀ n, Q n ≤ T)
    (h : P.commutant ≤ limitHull (fun n => (Q n).commutant))
    (ha : Apart T X) (hx : Approximable X) (he : chargeAt Ω P T X ≠ ⊤) :
    Tendsto (fun n => chargeAt Ω P (Q n) X) atTop (𝓝 0) := by
  obtain ⟨S,hs⟩ := hx
  let E := chargeAt Ω P T X
  have hl := Transfers.tendsto (v.recovery.single hs) hs ((hp 0).trans (hq 0)) ha
  refine tendsto_order.mpr ⟨fun r hr => (not_lt_of_ge zero_le hr).elim, ?_⟩
  intro r hr
  by_contra hn
  have ht : ∃ᶠ n in atTop, r ≤ chargeAt Ω P (Q n) X :=
    (not_eventually.mp hn).mono fun _ => le_of_not_gt
  have hu : r + E ≤ E := by
    apply le_of_tendsto (hl.const_add r)
    refine Eventually.of_forall fun j => ?_
    have h₁ := limitHull.right_information h v.unit hp hq (hs.factor j)
      (ha.symm.mono (hs.subset j) le_rfl)
    have h₂ := ENNReal.tendsto_ofReal (h₁.const_sub (mutualInfo Ω (S j) T))
    apply le_of_tendsto_of_frequently (h₂.const_add r)
    refine ht.mono fun n hn => ?_
    exact (add_le_add hn (change_le (hs.factor j) (hs.subset j) Ω (Q n) T)).trans_eq
      (v.charge_inclusion (hp n) (hq n) ha ⟨_,hs⟩).symm
  exact hr.not_ge ((ENNReal.add_le_add_iff_right he).mp (hu.trans_eq (zero_add E).symm))

end UniqueCFT.Entropy.PulseWord.Algebra
end
