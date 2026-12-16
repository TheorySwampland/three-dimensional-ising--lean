module

public import UniqueCFT.Entropy.WordUnitary
public import UniqueCFT.Entropy.WordConditional
public import UniqueCFT.Entropy.WordCompression
import Mathlib.Tactic.Linarith

/-!
# Data processing by an internal unitary with a pure auxiliary matrix

The enlarged matrix algebra is unchanged by an internal unitary.
Retaining just the auxiliary matrix after this unitary can only decrease
the information increment between nested commuting partners.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B P Q : VonNeumannAlgebra H} {Ω : H}

theorem FiniteChain.gain_le (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1)
    (ha : Factor A) (hb : Factor B) (hab : Apart A B)
    (hpq : P ≤ Q) (hq : Apart Q (join A B)) :
    mutualInfo Ω A Q - mutualInfo Ω A P ≤
      mutualInfo Ω (join A B) Q - mutualInfo Ω (join A B) P := by
  have hqa := hq.mono le_rfl (le_join_left A B)
  have hqb := hq.mono le_rfl (le_join_right A B)
  have hp := hf ha hb hab (hqa.mono hpq le_rfl) (hqb.mono hpq le_rfl)
  have hq' := hf ha hb hab hqa hqb
  have hm := hb.mutual_mono hΩ (join_mono hpq le_rfl) (hqb.join_left hab).symm
  linarith only [hp, hq', hm]

theorem FiniteChain.internal_gain_le (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1)
    (ha : Factor A) (hb : Factor B) (hab : Apart A B)
    (hpq : P ≤ Q) (hq : Apart Q (join A B)) {u : unitary (H →L[ℂ] H)}
    (hu : u.val ∈ join A B) :
    mutualInfo (motion u Ω) A Q - mutualInfo (motion u Ω) A P ≤
      mutualInfo Ω (join A B) Q - mutualInfo Ω (join A B) P := by
  have hi := conjugate_inv (motion u) (join A B)
  rw [conjugate_internal hu, conjugate_join] at hi
  have h₁ := mutualInfo_conjugate (motion u) hΩ (conjugate (motion u)⁻¹ A) P
  have h₂ := mutualInfo_conjugate (motion u) hΩ (conjugate (motion u)⁻¹ A) Q
  rw [← conjugate_mul, mul_inv_cancel, conjugate_one,
    conjugate_partner hu (hq.mono hpq le_rfl).symm] at h₁
  rw [← conjugate_mul, mul_inv_cancel, conjugate_one, conjugate_partner hu hq.symm] at h₂
  rw [h₁, h₂]
  have h := hf.gain_le hΩ (ha.conjugate (motion u)⁻¹) (hb.conjugate (motion u)⁻¹)
    (hab.conjugate (motion u)⁻¹) hpq (by rwa [hi])
  rwa [hi] at h

namespace Amplification

theorem channel_gain_le {n : ℕ} [NeZero n] (i : Fin n) (hΩ : ‖Ω‖ = 1)
    (hf : FiniteChain (put i Ω)) (ha : Factor A)
    (hpq : P ≤ Q) (hq : Apart Q A)
    {u : unitary (Space (Fin n) H →L[ℂ] Space (Fin n) H)}
    (hu : u.val ∈ ampli (Fin n) A) :
    mutualInfo (motion u (put i Ω)) (ancilla (Fin n) H) (lift (Fin n) Q) -
      mutualInfo (motion u (put i Ω)) (ancilla (Fin n) H) (lift (Fin n) P) ≤
      mutualInfo Ω A Q - mutualInfo Ω A P := by
  have he : ‖put i Ω‖ = 1 := by rw [put_norm, hΩ]
  rw [ampli, join_comm] at hu
  have h := hf.internal_gain_le he (ancilla_factor n hΩ) (lift_factor (Fin n) ha)
    (apart_ancilla _ _).symm (lift_mono _ hpq)
    ((apart_ancilla _ _).join_right (lift_apart _ hq)) hu
  rw [join_comm, ← ampli, (mutual_copy i hΩ A Q).2, (mutual_copy i hΩ A P).2] at h
  exact h

end Amplification
end UniqueCFT.Entropy.PulseWord.Algebra
end
