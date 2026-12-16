module

public import UniqueCFT.Entropy.Pulse.Increment

/-!
# A common cap on the two rails

The cap contributes only the increment between the two joint algebras.
Consequently the mixed identity without the cap yields path independence
with the same cap attached to each successive test.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q R X Y W Z : VonNeumannAlgebra H}

theorem chargeAt_self (Ω : H) (P X : VonNeumannAlgebra H) : chargeAt Ω P P X = 0 := by
  refine le_antisymm (chargeAt_le fun A _ _ => ?_) zero_le
  simp [change]

theorem Vacuum.charge_inclusion (v : Vacuum Ω) (hpq : P ≤ Q) (hqr : Q ≤ R)
    (hr : Apart R X) (hx : Approximable X) :
    chargeAt Ω P R X = chargeAt Ω P Q X + chargeAt Ω Q R X :=
  (v.recovery.chain v.unit v.finite (adjoins Ω)).inclusion hpq hqr hr hx

/-- Increase the first rail and then the second. Both tests carry the
same fixed exterior cap. -/
def railCharge (Ω : H) (Z P Q X Y : VonNeumannAlgebra H) : ℝ≥0∞ :=
  chargeAt Ω P Q (join X Z) + chargeAt Ω X Y (join Q Z)

theorem railCharge_eq (v : Vacuum Ω) (hpq : P ≤ Q) (hxy : X ≤ Y)
    (ha : Apart Q Y) (hb : Apart Q Z) (hc : Apart Y Z)
    (hq : Approximable Q) (hx : Approximable X) (hz : Approximable Z) :
    railCharge Ω Z P Q X Y =
      chargeAt Ω P Q X + chargeAt Ω X Y Q + chargeAt Ω (join P X) (join Q Y) Z := by
  have hu := v.recovery.split v.unit v.finite (adjoins Ω) hpq
    (ha.mono le_rfl hxy) hb (hc.mono hxy le_rfl) hx hz
  have hv := v.recovery.split v.unit v.finite (adjoins Ω) hxy ha.symm hc hb hq hz
  rw [join_comm X Q, join_comm Y Q] at hv
  rw [railCharge, hu, hv, v.charge_inclusion (join_mono hpq le_rfl)
    (join_mono le_rfl hxy) (hb.join_left hc) hz]
  ac_rfl

theorem Balanced.with_cap (h : Balanced Ω P Q X Y) (v : Vacuum Ω)
    (hpq : P ≤ Q) (hxy : X ≤ Y) (ha : Apart Q Y) (hb : Apart Q Z) (hc : Apart Y Z)
    (hp : Approximable P) (hq : Approximable Q)
    (hx : Approximable X) (hy : Approximable Y) (hz : Approximable Z) :
    railCharge Ω Z P Q X Y = railCharge Ω Z X Y P Q := by
  rw [railCharge_eq v hpq hxy ha hb hc hq hx hz,
    railCharge_eq v hxy hpq ha.symm hc hb hy hp hz, join_comm X P, join_comm Y Q, h]

/-- The only mixed rectangle needed in concatenation is the upper
increment of the second piece against the lower increment of the first. -/
theorem railCharge_add (v : Vacuum Ω) (hpq : P ≤ Q) (hqr : Q ≤ R)
    (hxy : X ≤ Y) (hyw : Y ≤ W) (ha : Apart R W) (hb : Apart R Z) (hc : Apart W Z)
    (hq : Approximable Q) (hr : Approximable R)
    (hx : Approximable X) (hy : Approximable Y) (hz : Approximable Z)
    (h : Balanced Ω Q R X Y) :
    railCharge Ω Z P R X W = railCharge Ω Z P Q X Y + railCharge Ω Z Q R Y W := by
  have ht := h.with_cap v hqr hxy (ha.mono le_rfl hyw) hb
    (hc.mono hyw le_rfl) hq hr hx hy hz
  have hi := v.charge_inclusion hpq hqr
    ((ha.mono le_rfl (hxy.trans hyw)).join_right hb)
    (v.recovery.join_approximable hx hz (hc.mono (hxy.trans hyw) le_rfl))
  have hj := v.charge_inclusion hxy hyw (ha.symm.join_right hc)
    (v.recovery.join_approximable hr hz hb)
  unfold railCharge at ht ⊢
  rw [hi, hj, add_assoc, ← add_assoc (chargeAt Ω Q R _), ht]
  ac_rfl

end UniqueCFT.Entropy.PulseWord.Algebra
end
