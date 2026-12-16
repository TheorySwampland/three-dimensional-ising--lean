module

public import UniqueCFT.Entropy.WordVacuum

/-!
# A finite cap on the varying side of an increment

The open middle region need only recover the opposite commutant after
adjoining the fixed test. The complete relative commutant then satisfies
the same identity, so no additional geometric duality is used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q T U Z : VonNeumannAlgebra H}

theorem ClosedOver.rejoin (h : ClosedOver P U) :
    join (cap P U) U = P.commutant := by
  have he := congrArg VonNeumannAlgebra.commutant h.cap_cap_eq
  change (join (cap P U) U).commutant.commutant = P.commutant at he
  rwa [VonNeumannAlgebra.commutant_commutant] at he

/-- A smaller geometric tube recovering the commutant suffices. -/
theorem closedOver_of_rejoin (hp : Apart P U) (ht : Apart T U)
    (he : join T U = P.commutant) : ClosedOver P U := by
  have htp : Apart T P := (le_join_left T U).trans_eq he
  have hsub : T ≤ cap P U := htp.join_right ht
  have hjoin : join (cap P U) U = P.commutant := by
    refine le_antisymm (join_le.mpr ⟨anti (le_join_left P U), hp.symm⟩) ?_
    exact he.symm.le.trans (join_mono hsub le_rfl)
  rw [ClosedOver, ← cap_cap]
  change (join (cap P U) U).commutant = P
  rw [hjoin, VonNeumannAlgebra.commutant_commutant]

/-- Remove the common remote tail by taking a relative commutant. -/
def truncateRail (P Z : VonNeumannAlgebra H) := meet P Z.commutant

theorem truncateRail_le (P Z : VonNeumannAlgebra H) : truncateRail P Z ≤ P :=
  (le_meet.mp le_rfl).1

theorem truncateRail_mono (h : P ≤ Q) (Z : VonNeumannAlgebra H) :
    truncateRail P Z ≤ truncateRail Q Z :=
  le_meet.mpr ⟨(truncateRail_le _ _).trans h, (le_meet.mp le_rfl).2⟩

theorem truncateRail_eq (P Z : VonNeumannAlgebra H) :
    truncateRail P Z = (join P.commutant Z).commutant := by
  rw [commutant_join, VonNeumannAlgebra.commutant_commutant]
  rfl

/-- Modular conjugation supplies an internal matrix approximation of
the truncated side. There is no condition on its boundary shape. -/
theorem Vacuum.truncate_approximable (v : Vacuum Ω) (hp : Approximable P)
    (hz : Approximable Z) (h : Z ≤ P) (hc : Cyclic P.commutant Ω)
    (ht : Cyclic (truncateRail P Z) Ω) : Approximable (truncateRail P Z) := by
  have ha := v.modular.commutant (ht.mono (truncateRail_le _ _)) hc hp
  have he : Apart P.commutant Z := anti h
  rw [truncateRail_eq] at ht ⊢
  exact v.modular.commutant (hc.mono (le_join_left _ _)) ht
    (v.recovery.join_approximable ha hz he)

theorem ClosedOver.cap_join (h : ClosedOver P U) (Z : VonNeumannAlgebra H) :
    cap (join (cap P U) Z) U = truncateRail P Z := by
  change (join (join (cap P U) Z) U).commutant = _
  rw [join_assoc, join_comm Z U, ← join_assoc, h.rejoin, truncateRail_eq]

/-- Removing the tail costs at most the inclusion increment seen from
the tail on the commutants. The large mutual informations can be infinite. -/
theorem Vacuum.truncate_charge_le (v : Vacuum Ω) (hpq : P ≤ Q) (hu : Apart Q U)
    (ht : (spatialGain Ω).test U) (hz : Approximable Z) (hZ : Z ≤ P)
    (cp : ClosedOver P U) (cq : ClosedOver Q U) :
    chargeAt Ω (truncateRail P Z) (truncateRail Q Z) U ≤
      chargeAt Ω P Q U + chargeAt Ω Q.commutant P.commutant Z := by
  have h₀ : Apart (cap P U) Z := anti (hZ.trans (le_join_left P U))
  have h₁ : Apart U Z := hu.symm.mono le_rfl (hZ.trans hpq)
  have h₂ := cap_apart P U
  have hsub := cap_anti hpq U
  have hdual : chargeAt Ω (cap Q U) (cap P U) U = chargeAt Ω P Q U :=
    Gain.Dual.eq v.dual hpq hu ht cp cq
  have hi : chargeAt Ω (cap (join (cap P U) Z) U) (cap (join (cap Q U) Z) U) U ≤
      chargeAt Ω (join (cap Q U) Z) (join (cap P U) Z) U :=
    v.dual (join_mono hsub le_rfl) (h₂.join_left h₁.symm) ht
  rw [cp.cap_join Z, cq.cap_join Z] at hi
  have hzy := v.recovery.split v.unit v.finite (adjoins Ω) hsub h₀ h₂ h₁.symm hz
    (spatial_approximable ht)
  have hyz := v.recovery.split v.unit v.finite (adjoins Ω) hsub h₂ h₀ h₁
    (spatial_approximable ht) hz
  rw [join_comm Z U, hyz, hdual, cp.rejoin, cq.rejoin] at hzy
  exact hi.trans ((le_add_left le_rfl).trans_eq hzy.symm)

end UniqueCFT.Entropy.PulseWord.Algebra
end
