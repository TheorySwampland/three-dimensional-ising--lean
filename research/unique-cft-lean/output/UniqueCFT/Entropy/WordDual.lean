module

public import UniqueCFT.Entropy.WordMatrixUnit
public import UniqueCFT.Entropy.WordRecovery
import Mathlib.Tactic.Linarith

/-!
# Commutant comparison by extracting a matrix factor

Fix a test factor `F ≤ X`. The remaining algebra is `Y = X ∩ F'`.
Finite-side purification converts the observed increment on the two
exteriors to an increment on the two interiors with `Y` adjoined.
The test-side chain then bounds this by the full increment on `X`.

This route requires internal approximation of the remaining algebra.
That property is explicit and is used only at the chain step.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X F : VonNeumannAlgebra H}

/-- A single finite-side purification constant for all commuting partners. -/
def Purifies (Ω : H) : Prop :=
  ∀ {F : VonNeumannAlgebra H}, Factor F → ∃ s : ℝ,
    ∀ P, Apart P F → mutualInfo Ω F P + mutualInfo Ω F (cap P F) = s

theorem Factor.approximable (hf : Factor F) : Approximable F := by
  refine ⟨fun _ => F, fun _ => hf, fun _ => le_rfl, ?_⟩
  intro x hx
  exact ⟨fun _ => x, ‖x‖, fun _ => hx, fun _ => le_rfl,
    fun _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩

/-- Commuting the exterior past a finite test leaves exactly the relative
commutant of that test in the full testing algebra. -/
theorem Factor.cap_exterior (hf : Factor F) (hfx : F ≤ X) (hp : Apart P X) :
    cap (cap P X) F = join P (meet X F.commutant) := by
  let Y := meet X F.commutant
  have hyf : Apart Y F := (le_meet.mp le_rfl).2
  have he := hf.closedOver ((hp.mono le_rfl hfx).join_left hyf)
  have hxy : join Y F = X := hf.join_relative hfx
  have e : cap (join P Y) F = cap P X := by
    rw [cap, join_assoc, hxy, cap]
  rw [← e, he.cap_cap_eq]

theorem Purifies.change_exterior (h : Purifies Ω) (hf : Factor F) (hfx : F ≤ X)
    (hp : Apart P X) (hq : Apart Q X) :
    change Ω F (cap Q X) (cap P X) =
      change Ω F (join P (meet X F.commutant)) (join Q (meet X F.commutant)) := by
  obtain ⟨s, hs⟩ := h hf
  have ep := hs _ ((cap_apart P X).mono le_rfl hfx)
  have eq := hs _ ((cap_apart Q X).mono le_rfl hfx)
  rw [hf.cap_exterior hfx hp] at ep
  rw [hf.cap_exterior hfx hq] at eq
  unfold change
  congr 1
  linarith only [ep, eq]

theorem Purifies.test_le (h : Purifies Ω) (hc : (vacuumGain Ω).Chain)
    (hf : Factor F) (hfx : F ≤ X) (hy : Approximable (meet X F.commutant))
    (hpq : P ≤ Q) (hq : Apart Q X) :
    change Ω F (cap Q X) (cap P X) ≤ chargeAt Ω P Q X := by
  let Y := meet X F.commutant
  have hyf : Apart Y F := (le_meet.mp le_rfl).2
  have hyx : Y ≤ X := (le_meet.mp le_rfl).1
  have e := hc.split hpq (hq.mono le_rfl hyx) (hq.mono le_rfl hfx)
    hyf hy hf.approximable
  have hxy : join Y F = X := hf.join_relative hfx
  rw [hxy] at e
  rw [Purifies.change_exterior h hf hfx (hq.mono hpq le_rfl) hq]
  change _ ≤ (vacuumGain Ω).fee P Q X
  rw [e]
  exact le_add_left (change_le hf le_rfl _ _ _)

/-- Duality under the additional relative approximation hypothesis. -/
theorem Purifies.dual (h : Purifies Ω) (hc : (vacuumGain Ω).Chain)
    (hr : ∀ {X F : VonNeumannAlgebra H}, Approximable X → Factor F → F ≤ X →
      Approximable (meet X F.commutant)) : (vacuumGain Ω).Dual := by
  intro P Q X hpq hq hx
  exact chargeAt_le fun _ hf hfx => Purifies.test_le h hc hf hfx (hr hx hf hfx) hpq hq

end UniqueCFT.Entropy.PulseWord.Algebra
end
