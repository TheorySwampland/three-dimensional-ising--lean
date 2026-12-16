module

public import UniqueCFT.Entropy.WordSwapLimit
public import UniqueCFT.Entropy.WordChannel
public import UniqueCFT.Entropy.WordPurifies
public import UniqueCFT.Entropy.WordJoint

/-!
# Transferring finite tests to a moving matrix approximation

For a test chart with matrix size `n`, adjoin a pure `n`-dimensional system.
Strong-star recovery on the entries gives internal unitaries converging to
the exact exchange. On the auxiliary factor the readings converge by
purification and lower semicontinuity. The chain rule bounds the difference
of the readings at each stage by the original increment.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P X : VonNeumannAlgebra H} {Ω : H} {n : ℕ} [NeZero n]

namespace Amplification

theorem exchange_info (i : Fin n) (e : Chart F n) (hΩ : ‖Ω‖ = 1) (hp : Apart P F) :
    mutualInfo (motion (swap e) (put i Ω)) (ancilla (Fin n) H) (lift (Fin n) P) =
      mutualInfo Ω F P := by
  have hn : ‖motion (swap e) (put i Ω)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, put_norm, hΩ]
  have he : motion (swap e) (motion (swap e) (put i Ω)) = put i Ω := by
    change (exchange e * exchange e) (put i Ω) = _
    rw [exchange_sq]
    rfl
  have h := mutualInfo_conjugate (motion (swap e)) hn (ancilla (Fin n) H) (lift (Fin n) P)
  rw [he, exchange_ancilla e hΩ,
    conjugate_partner (exchange_mem e le_rfl) ((lift_apart _ hp).join_right
      (apart_ancilla _ _)).symm, (mutual_copy i hΩ F P).1] at h
  exact h.symm

theorem exchange_info_limit (i : Fin n) (e : Chart F n) (hΩ : ‖Ω‖ = 1) (hp : Apart P F)
    {u : ℕ → unitary (Space (Fin n) H →L[ℂ] Space (Fin n) H)}
    (hv : ∀ v, Tendsto (fun m => (u m).val v) atTop (𝓝 (exchange e v))) :
    Tendsto (fun m => mutualInfo (motion (u m) (put i Ω)) (ancilla (Fin n) H) (lift (Fin n) P))
      atTop (𝓝 (mutualInfo Ω F P)) := by
  rw [← exchange_info i e hΩ hp]
  exact (ancilla_factor n hΩ).mutual_tendsto
    (by rw [LinearIsometryEquiv.norm_map, put_norm, hΩ]) (apart_ancilla _ _).symm
    (hv (put i Ω)) (fun m => by rw [LinearIsometryEquiv.norm_map, put_norm, hΩ])

end Amplification

open Amplification

theorem sequenceTransfer_of_chain (hΩ : ‖Ω‖ = 1)
    (hf : ∀ k : ℕ, [NeZero k] → FiniteChain (put (0 : Fin k) Ω)) :
    SequenceTransfer Ω := by
  intro S X hs F P Q hF hx hpq hq
  obtain ⟨k, hk, ⟨e⟩⟩ := hF
  let _ : NeZero k := ⟨hk⟩
  obtain ⟨u, hu, hv⟩ := exchange_limit e hx hs
  let read (T : VonNeumannAlgebra H) (m : ℕ) :=
    mutualInfo (motion (u m) (put (0 : Fin k) Ω)) (ancilla (Fin k) H) (lift (Fin k) T)
  exact ⟨read P, read Q, exchange_info_limit 0 e hΩ (hq.mono hpq hx) hv,
    exchange_info_limit 0 e hΩ (hq.mono le_rfl hx) hv, Eventually.of_forall fun m =>
      channel_gain_le 0 hΩ (hf k) (hs.factor m) hpq (hq.mono le_rfl (hs.subset m)) (hu m)⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
