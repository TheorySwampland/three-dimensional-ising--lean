module

public import UniqueCFT.Entropy.Curve.PinAverage
import UniqueCFT.Entropy.SweepAnnulus
import Mathlib.Tactic.Ring

/-! Reading an exterior classical record and enlarging a quantum
region can be done in either order. The comparison is an equality
of averaged quantities on the same lattice placement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open MeasureTheory Set

variable (S : Finset Site → Finset Site → ℝ) {N : ℝ} {P B U V D T : Set ℂ}

theorem pinReading_symm (N : ℝ) (P B U V : Set ℂ) :
    pinReading S N P B U V = pinReading S N P B V U :=
  integral_congr_ae (.of_forall fun _ => cmi_symm _ _ _ _)

theorem pinReading_chain (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hu : Window U) (hv : Window V) (hd : Window D) :
    pinReading S N P B (U ∪ D) V =
      pinReading S N P B U V + pinReading S N P (B ∪ U) D V := by
  rw [pinReading_eq S hN hp hb (hu.union hd) hv,pinReading_eq S hN hp hb hu hv,
    pinReading_eq S hN hp (hb.union hu) hd hv]
  rw [union_comm B U,show (U ∪ D) ∪ B = D ∪ (U ∪ B) by ac_rfl]
  ring

theorem readReading_chain (hN : 0 < N) (hp : Window P) (hu : Window U)
    (hd : Window D) (ht : Window T) :
    readReading S N P U (D ∪ T) =
      readReading S N P U D + readReading S N (P ∪ D) U T := by
  rw [readReading_eq S hN hp hu (hd.union ht),readReading_eq S hN hp hu hd,
    readReading_eq S hN (hp.union hd) hu ht,union_assoc P D T]
  ring

/-- The information of a classical read with V, after B is already
available as a full quantum region. -/
def readGain (N : ℝ) (P B V T : Set ℂ) :=
  readReading S N P (B ∪ V) T - readReading S N P B T

theorem pinReading_record (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hu : Window U) (hv : Window V) (ht : Window T) :
    pinReading S N P B U V + readGain S N P (B ∪ U) V T =
      pinReading S N (P ∪ T) B U V + readGain S N P B V T := by
  rw [pinReading_eq S hN hp hb hu hv,pinReading_eq S hN (hp.union ht) hb hu hv,
    readGain,readGain,readReading_eq S hN hp ((hb.union hu).union hv) ht,
    readReading_eq S hN hp (hb.union hu) ht,readReading_eq S hN hp (hb.union hv) ht,
    readReading_eq S hN hp hb ht,union_comm B U]
  ring

theorem pinReading_far (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hu : Window U) (hv : Window V) :
    pinReading S N P B U V =
      pinReading S N P ∅ U (B ∪ V) - pinReading S N P ∅ U B := by
  rw [pinReading_eq S hN hp hb hu hv,pinReading_eq S hN hp window_empty hu (hb.union hv),
    pinReading_eq S hN hp window_empty hu hb]
  simp only [union_empty,empty_union,union_assoc]
  ring

end UniqueCFT.Entropy.Sweep.Curve
end
