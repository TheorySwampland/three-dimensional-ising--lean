module

public import UniqueCFT.Entropy.FiniteArm.Law
public import UniqueCFT.Entropy.Contact.Arm

/-!
# Finite-arm law of a spatial net from finite-length bounds

For each fixed first length, one bound uniform in the second length
suffices. This condition permits an infinite initial slope.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.FiniteArm

open Set Sweep PulseWord.Algebra TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {r u v w : ℝ}

theorem cut_mono_left (hn : StraightNet Ω M r) (hΩ : ‖Ω‖ = 1)
    (hu : 0 < u) (hv : 0 < v) (hw : u ≤ w) :
    cutContact Ω M r 0 u v ≤ cutContact Ω M r 0 w v := by
  rw [hn.swap hΩ _ hu hv,hn.swap hΩ _ (hu.trans_le hw) hv]
  apply chargeAt_mono
  apply hn.isotone
  rw [leftAt_zero,leftAt_zero]
  exact leftArm_mono r hw

theorem Law.of_net [SeparableSpace H] (hn : StraightNet Ω M r) (hΩ : ‖Ω‖ = 1)
    (hb : ∀ a, 0 < a → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ b, 0 < b → cutContact Ω M r 0 a b ≤ B) :
    Law (netContact Ω M r) := by
  have hf {a b : ℝ} (ha : 0 < a) (hc : 0 < b) : cutContact Ω M r 0 a b ≠ ⊤ := by
    obtain ⟨B,hB,h⟩ := hb a ha
    exact ne_top_of_le_ne_top hB (h b hc)
  refine ⟨fun _ _ _ _ => netContact_nonneg _ _ _ _ _,?_,?_,?_⟩
  · intro a ha b hc d hd hle
    rcases ha.eq_or_lt with h|h
    · simp [← h,netContact]
    rcases (show 0 ≤ b from hc).eq_or_lt with e|e
    · rw [← e,show netContact Ω M r a 0 = 0 by simp [netContact]]
      exact netContact_nonneg _ _ _ _ _
    rw [netContact_eq _ _ _ h e,netContact_eq _ _ _ h (e.trans_le hle)]
    exact ENNReal.toReal_mono (hf h (e.trans_le hle)) (hn.monotone_right a hle)
  · intro a b d ha hc hd
    rcases ha.eq_or_lt with ha|ha
    · simp [← ha,netContact]
    rcases hc.eq_or_lt with hc|hc
    · simp [← hc,netContact]
    rcases hd.eq_or_lt with hd|hd
    · simp [← hd,netContact]
    have hac := add_pos ha hc
    have hcd := add_pos hc hd
    rw [netContact_eq _ _ _ ha hcd, netContact_eq _ _ _ hc hd,
      netContact_eq _ _ _ ha hc, netContact_eq _ _ _ hac hd,
      ← ENNReal.toReal_add (hf ha hcd) (hf hc hd),
      ← ENNReal.toReal_add (hf ha hc) (hf hac hd),hn.chain hΩ ha hc hd]
  · intro a ha
    rcases ha.eq_or_lt with h|h
    · exact ⟨0,by rintro _ ⟨_,_,rfl⟩; simp [← h,netContact]⟩
    obtain ⟨B,hB,hu⟩ := hb a h
    refine ⟨B.toReal,?_⟩
    rintro _ ⟨b,_,rfl⟩
    unfold netContact
    split
    · next he => exact ENNReal.toReal_mono hB (hu b he.2)
    · exact ENNReal.toReal_nonneg

end UniqueCFT.Entropy.FiniteArm
end
