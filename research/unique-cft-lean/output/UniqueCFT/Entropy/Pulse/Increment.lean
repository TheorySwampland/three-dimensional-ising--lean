module

public import UniqueCFT.Entropy.Contact.Gain
import Mathlib.Tactic.Linarith

/-!
# Exchanging two finite inclusion increments

The rectangle is stated additively in the nonnegative extended reals.
Only its proof for a finite probe uses differences of absolute mutual
information. No increment is required to be a tensor factor.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open MeasureTheory Filter Kosaki
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X Y : VonNeumannAlgebra H}

/-- The increase measured along either order of a rectangle is the same. -/
def Balanced (Ω : H) (P Q X Y : VonNeumannAlgebra H) : Prop :=
  chargeAt Ω P Q X + chargeAt Ω X Y Q = chargeAt Ω X Y P + chargeAt Ω P Q Y

theorem FiniteInfo.mutual_mono (hf : FiniteInfo Ω X Q) (hΩ : ‖Ω‖ = 1) (h : P ≤ Q) :
    mutualInfo Ω X P ≤ mutualInfo Ω X Q :=
  setIntegral_mono_on (hf.mono hΩ le_rfl h) hf measurableSet_Ioi
    (fun _ ht => sub_le_sub (resolvent_mono hΩ le_rfl h ht) le_rfl)

/-- Recover the charge on an arbitrary inclusion when both absolute
readings of the full test are finite. -/
theorem FiniteInfo.charge_inclusion (hf : FiniteInfo Ω X Q) (hΩ : ‖Ω‖ = 1)
    (hr : Recovery Ω) (hx : Approximable X) (hpq : P ≤ Q) (ha : Apart Q X) :
    chargeAt Ω P Q X = ENNReal.ofReal (mutualInfo Ω X Q - mutualInfo Ω X P) := by
  obtain ⟨S, hs⟩ := hx
  have hq := hf.tendsto_inner_left hΩ ha.symm (hs.inner Ω)
  have hp := (hf.mono hΩ le_rfl hpq).tendsto_inner_left hΩ
    (ha.symm.mono le_rfl hpq) (hs.inner Ω)
  exact tendsto_nhds_unique (Transfers.tendsto (hr.single hs) hs hpq ha)
    (ENNReal.tendsto_ofReal (hq.sub hp))

/-- Finite mutual information at the largest corner suffices. -/
theorem FiniteInfo.balanced (hf : FiniteInfo Ω Q Y) (hΩ : ‖Ω‖ = 1) (hr : Recovery Ω)
    (hp : Approximable P) (hq : Approximable Q) (hx : Approximable X) (hy : Approximable Y)
    (hpq : P ≤ Q) (hxy : X ≤ Y) (ha : Apart Q Y) :
    Balanced Ω P Q X Y := by
  have hq' := hf.swap hΩ ha
  have hp' := hf.mono hΩ hpq le_rfl
  have hx' := hq'.mono hΩ hxy le_rfl
  unfold Balanced
  rw [hx'.charge_inclusion hΩ hr hx hpq (ha.mono le_rfl hxy),
    hf.charge_inclusion hΩ hr hq hxy ha.symm,
    hp'.charge_inclusion hΩ hr hp hxy (ha.symm.mono le_rfl hpq),
    hq'.charge_inclusion hΩ hr hy hpq ha,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (hx'.mutual_mono hΩ hpq))
      (sub_nonneg.mpr (hf.mutual_mono hΩ hxy)),
    ← ENNReal.ofReal_add (sub_nonneg.mpr (hp'.mutual_mono hΩ hxy))
      (sub_nonneg.mpr (hq'.mutual_mono hΩ hpq)),
    mutual_swap hΩ (ha.symm.mono hxy le_rfl), mutual_swap hΩ (ha.symm.mono hxy hpq),
    mutual_swap hΩ ha.symm, mutual_swap hΩ (ha.symm.mono le_rfl hpq)]
  congr 1
  linarith

end UniqueCFT.Entropy.PulseWord.Algebra
end
