module

public import UniqueCFT.Entropy.Curve.PinChain
public import UniqueCFT.Entropy.Curve.Conserve
import Mathlib.Tactic.Ring

/-! A mixed comparison uses two pairs of regions. P and Q are
classical spin records. B and C are retained as full quantum systems.
Keeping the same probe V makes all intermediate terms telescope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set

variable (S : Finset Site → Finset Site → ℝ)

def conditionalEntropy (N : ℝ) (P B V : Set ℂ) :=
  pinEntropy S N P (B ∪ V) - pinEntropy S N P B

def increment (N : ℝ) (P B Q C V : Set ℂ) :=
  conditionalEntropy S N P B V - conditionalEntropy S N Q C V

def mixedPair (N : ℝ) (X B P : Set ℂ) :=
  readReading S N ∅ X P + pinReading S N P ∅ X B

variable {N : ℝ} {P B Q C U V T : Set ℂ}

theorem increment_chain (N : ℝ) (P B Q C T U V : Set ℂ) :
    increment S N P B T U V = increment S N P B Q C V + increment S N Q C T U V := by
  unfold increment
  ring

theorem increment_pin (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hu : Window U) (hv : Window V) :
    increment S N P B P (B ∪ U) V = pinReading S N P B U V := by
  rw [pinReading_eq S hN hp hb hu hv,union_comm B U]
  unfold increment conditionalEntropy
  ring

theorem increment_read (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hv : Window V) (ht : Window T) :
    increment S N P B (P ∪ T) B V = readGain S N P B V T := by
  rw [readGain,readReading_eq S hN hp (hb.union hv) ht,readReading_eq S hN hp hb ht]
  unfold increment conditionalEntropy
  ring

theorem mixedPair_eq (hN : 0 < N) (hv : Window V) (hb : Window B) (hp : Window P)
    (hempty : ∀ s, S s ∅ = 0) :
    mixedPair S N V B P = pinEntropy S N ∅ V - conditionalEntropy S N P B V := by
  have hz : pinEntropy S N P ∅ = 0 := by
    have he (ω) : sites ω (magnify N ∅) = ∅ := by
      rw [magnify,image_empty]
      ext i
      simp only [mem_sites Bornology.isBounded_empty,notMem_empty,Finset.notMem_empty]
    simp only [pinEntropy,pinValue,he,hempty,MeasureTheory.integral_zero]
  rw [mixedPair,readReading_eq S hN window_empty hv hp,pinReading_eq S hN hp window_empty hv hb,
    conditionalEntropy,empty_union,union_empty,empty_union,hz,union_comm B V]
  ring

theorem increment_mixed (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hq : Window Q) (hc : Window C) (hv : Window V) (hempty : ∀ s, S s ∅ = 0) :
    increment S N P B Q C V = mixedPair S N V C Q - mixedPair S N V B P := by
  rw [mixedPair_eq S hN hv hc hq hempty,mixedPair_eq S hN hv hb hp hempty,increment]
  ring

theorem increment_cut (hN : 0 < N) (hp : Window P) (hb : Window B)
    (hu : Window U) (hv : Window V) (ht : Window T) :
    pinReading S N P B (U ∪ T) V =
      readGain S N P B V T + pinReading S N (P ∪ T) B U V +
        increment S N (P ∪ T) (B ∪ U) P (B ∪ U ∪ T) V := by
  rw [← increment_pin S hN hp hb (hu.union ht) hv,← increment_read S hN hp hb hv ht,
    ← increment_pin S hN (hp.union ht) hb hu hv,union_assoc B U T]
  unfold increment
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def comparison (Ω : H) (M D : Set ℂ → VonNeumannAlgebra H) (P B Q C V : Set ℂ) :=
  chargeAt Ω (join (M B) (D P)) (join (M C) (D Q)) (M V)

def IncrementTransfers (N : ℕ → ℝ) (Ω : H) (M D : Set ℂ → VonNeumannAlgebra H)
    (P B Q C V : Set ℂ) : Prop :=
  Converges (fun n => increment S (N n) P B Q C V) (comparison Ω M D P B Q C V)

def PinTransfers (N : ℕ → ℝ) (Ω : H) (M D : Set ℂ → VonNeumannAlgebra H)
    (P B U V : Set ℂ) : Prop :=
  IncrementTransfers S N Ω M D P B P (B ∪ U) V

end UniqueCFT.Entropy.Sweep.Curve
end
