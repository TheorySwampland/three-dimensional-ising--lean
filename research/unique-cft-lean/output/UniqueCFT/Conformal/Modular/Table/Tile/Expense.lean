module

public import UniqueCFT.Entropy.Pulse.Removal
import Mathlib.Tactic.Linarith

/-! The cost of retaining the entire right arm while raising one
upper rail. The first disk of the arm is the only extra region
against which the modified rail must be tested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X A D Y : VonNeumannAlgebra H}

/-- A cut with its far arm still available to every measurement. -/
structure Cut (Ω : H) (P X A D Y : VonNeumannAlgebra H) : Prop where
  disk : D ≤ A
  apart : Apart A Y
  arm : (spatialGain Ω).test Y
  tail : Approximable X
  exterior : cap A Y = join P X
  recover : ClosedOver A Y
  finite : chargeAt Ω D A Y ≠ ⊤

namespace Cut

variable (d : Cut Ω P X A D Y)
include d

theorem identifies : (join P (join X Y)).commutant = A := by
  rw [← join_assoc, ← d.exterior]
  exact d.recover.cap_cap_eq

theorem tail_arm : Apart X Y :=
  (cap_apart A Y).mono ((le_join_right P X).trans_eq d.exterior.symm) le_rfl

theorem tail_disk : Apart X D :=
  (le_join_right P X).trans (d.exterior.symm.le.trans (anti (d.disk.trans (le_join_left A Y))))

theorem approximable (v : Vacuum Ω) : Approximable (join X Y) :=
  v.recovery.join_approximable d.tail (spatial_approximable d.arm) d.tail_arm

theorem extra (v : Vacuum Ω) (hp : P ≤ Q) (hy : Apart Q Y) (hd : Apart Q D) :
    chargeAt Ω (join P X) (join Q X) Y ≤ chargeAt Ω D A Y := by
  have hb : join Q X ≤ cap D Y := (hd.join_right hy).join_left
    (d.tail_disk.join_right d.tail_arm)
  have ht : chargeAt Ω (cap A Y) (cap D Y) Y ≤ chargeAt Ω D A Y :=
    v.dual d.disk d.apart d.arm
  rw [d.exterior, v.charge_inclusion (join_mono hp le_rfl) hb
    (cap_apart D Y) (spatial_approximable d.arm)] at ht
  exact le_trans (le_add_right le_rfl) ht

theorem expense (v : Vacuum Ω) (hp : P ≤ Q) (hx : Apart Q X)
    (hy : Apart Q Y) (hd : Apart Q D) :
    chargeAt Ω P Q (join X Y) ≤ chargeAt Ω P Q X + chargeAt Ω D A Y := by
  rw [v.recovery.split v.unit v.finite (adjoins Ω) hp hx hy d.tail_arm
    d.tail (spatial_approximable d.arm)]
  exact add_le_add le_rfl (d.extra v hp hy hd)

theorem expense_finite (v : Vacuum Ω) (hp : P ≤ Q) (hx : Apart Q X)
    (hy : Apart Q Y) (hd : Apart Q D) (hf : chargeAt Ω P Q X ≠ ⊤) :
    chargeAt Ω P Q (join X Y) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, d.finite⟩) (d.expense v hp hx hy hd)

theorem expense_real (v : Vacuum Ω) (hp : P ≤ Q) (hx : Apart Q X)
    (hy : Apart Q Y) (hd : Apart Q D) (hf : chargeAt Ω P Q X ≠ ⊤) :
    (chargeAt Ω P Q (join X Y)).toReal ≤
      (chargeAt Ω P Q X).toReal + (chargeAt Ω D A Y).toReal := by
  rw [← ENNReal.toReal_add hf d.finite]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,d.finite⟩) (d.expense v hp hx hy hd)

end Cut

variable {ι : Type*} [Preorder ι] (r : RailFamily Ω ι) {i j : ι}

theorem upper_finite (h : i ≤ j) :
    chargeAt Ω (r.upper i) (r.upper j) (join (r.lower i) r.cap) ≠ ⊤ :=
  (ENNReal.add_ne_top.mp (r.finite h)).1

/-- The original signed cap cancels exactly. -/
theorem expense_signed (v : Vacuum Ω) (d : Cut Ω (r.upper i) (join (r.lower i) r.cap) A D Y)
    (flat : ι) (h : i ≤ j) (he : r.lower i = r.lower j)
    (hy : Apart (r.upper j) Y) (hd : Apart (r.upper j) D) :
    (chargeAt Ω (r.upper i) (r.upper j) (join (join (r.lower i) r.cap) Y)).toReal ≤
      r.signed flat j - r.signed flat i + (chargeAt Ω D A Y).toReal := by
  have hx := (r.apart j).join_right (r.upper_cap j)
  rw [← he] at hx
  rw [r.signed_upper v flat h he, add_sub_cancel_left]
  exact d.expense_real v (r.upper_mono h) hx hy hd (upper_finite r h)

end UniqueCFT.Modular.Table.Tile
end
