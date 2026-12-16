module

public import UniqueCFT.Entropy.WordMotion
public import UniqueCFT.Entropy.WordPath

/-!
# Two readings of a pulse tube

An isometry identifying the central tube at successive cuts transports
all three algebras in the reading. Symmetry then gives the two reversed
readings required by the conditional-information chain rule.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Cuts (Ω : H) (L : Path → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (R : Path → VonNeumannAlgebra H) (u : Path → Motion H) : Prop where
  fixes : ∀ q, u q Ω = Ω
  right_join : ∀ q r, R (q ++ r) = join (R q) (conjugate (u q) (R r))
  left_join : ∀ p q, conjugate (u q) (L (p ++ q)) = join (conjugate (u q) (L q)) (L p)
  tube : ∀ q, join D (R q) = conjugate (u q) (join D (L q))
  test_left : ∀ p, (spatialGain Ω).test (L p)
  test_disk : (spatialGain Ω).test D
  test_right : ∀ q, (spatialGain Ω).test (R q)
  ld : ∀ p, Apart (L p) D
  dr : ∀ q, Apart D (R q)
  lr : ∀ p q, Apart (L p) (R q)
  ll : ∀ p q, Apart (L p) (conjugate (u q) (L q))
  rr : ∀ q r, Apart (R q) (conjugate (u q) (R r))
  nil_left : L [] ≤ D
  nil_right : R [] ≤ D

namespace Cuts

variable {Ω : H} {L R : Path → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {u : Path → Motion H} (h : Cuts Ω L D R u)

private theorem zero {A B : VonNeumannAlgebra H} (ha : A ≤ D) :
    (spatialGain Ω).info A D B = 0 := by
  change chargeAt Ω D (join D A) B = 0
  rw [show join D A = D from le_antisymm (join_le.mpr ⟨le_rfl, ha⟩) (le_join_left _ _)]
  apply le_antisymm _ bot_le
  exact chargeAt_le fun _ _ _ => by simp [change]

private theorem four {A B C E : VonNeumannAlgebra H}
    (ha : (spatialGain Ω).test A) (hb : (spatialGain Ω).test B)
    (hc : (spatialGain Ω).test C) (he : (spatialGain Ω).test E)
    (hab : Apart A B) (hac : Apart A C) (hae : Apart A E)
    (hbc : Apart B C) (hbe : Apart B E) (hce : Apart C E) :
    (spatialGain Ω).cut.Four A B C E :=
  ⟨⟨hab, ha, hb⟩, ⟨hac, ha, hc⟩, ⟨hae, ha, he⟩,
    ⟨hbc, hb, hc⟩, ⟨hbe, hb, he⟩, ⟨hce, hc, he⟩⟩

include h in
theorem test_move (q : Path) {A : VonNeumannAlgebra H} (ha : (spatialGain Ω).test A) :
    (spatialGain Ω).test (conjugate (u q) A) := by
  simpa only [h.fixes] using spatial_test_conjugate (u q) ha

def pair (h : Cuts Ω L D R u) (p q r : Path) : (spatialGain Ω).cut.Pair where
  left := L p
  right := conjugate (u q) (R r)
  disk₁ := D
  disk₂ := conjugate (u q) D
  arm₁ := R q
  arm₂ := conjugate (u q) (L q)
  first := by
    have he : conjugate (u q) (R r) ≤ R (q ++ r) := by
      rw [h.right_join]; exact le_join_right _ _
    exact four (h.test_left p) h.test_disk (h.test_right q) (h.test_move q (h.test_right r))
      (h.ld p) (h.lr p q) ((h.lr p (q ++ r)).mono le_rfl he) (h.dr q)
      ((h.dr (q ++ r)).mono le_rfl he) (h.rr q r)
  second := by
    have he : L p ≤ conjugate (u q) (L (p ++ q)) := by
      rw [h.left_join]; exact le_join_right _ _
    exact four (h.test_move q (h.test_right r)) (h.test_move q h.test_disk)
      (h.test_move q (h.test_left q)) (h.test_left p)
      ((h.dr r).symm.conjugate _) ((h.lr q r).symm.conjugate _)
      (((h.lr (p ++ q) r).symm.conjugate _).mono le_rfl he)
      ((h.ld q).symm.conjugate _) (((h.ld (p ++ q)).symm.conjugate _).mono le_rfl he)
      (h.ll p q).symm
  tube := (h.tube q).trans (conjugate_join _ _ _)

include h in
theorem reverse (v : Vacuum Ω) (p q r : Path) :
    (spatialGain Ω).info (L p) D (R r) =
      (spatialGain Ω).info (conjugate (u q) (R r)) (conjugate (u q) D)
        (conjugate (u q) (L p)) := by
  rw [v.symmetric (h.test_left p) (h.test_right r) (h.ld p) (h.lr p r) (h.dr r)]
  simpa only [h.fixes] using (spatial_info_conjugate (u q) v.unit (R r) D (L p)).symm

include h in
theorem realizes (v : Vacuum Ω) :
    (spatialGain Ω).cut.Realizes (fun p q => (spatialGain Ω).info (L p) D (R q)) where
  nil_left _ := zero h.nil_left
  nil_right p :=
    (v.symmetric (h.test_left p) (h.test_right []) (h.ld p) (h.lr p []) (h.dr [])).trans
      (zero h.nil_right)
  cuts p q r := by
    refine ⟨h.pair p q r, ?_, rfl, ?_, h.reverse v q q r⟩
    · rw [h.right_join]
      rfl
    · have he := h.reverse v (p ++ q) q r
      rw [h.left_join] at he
      exact he

end Cuts
end UniqueCFT.Entropy.Pulse
end
