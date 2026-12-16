module

public import UniqueCFT.Entropy.Curve.CopyLift
public import UniqueCFT.Entropy.WordConditional

/-! Two classical-register chain identities. Each one follows from
the corresponding finite-factor identity on the copied state. No
finiteness or approximation assumption on the third algebra enters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification

def MatrixChains (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ (n : ℕ) [NeZero n] (v : Space (Fin n) H), ‖v‖ = 1 → FiniteChain v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E P F : VonNeumannAlgebra H} {Ω : H}

namespace RecordChart
variable {n : ℕ} [NeZero n] (e : RecordChart E n)

theorem record_left (hΩ : ‖Ω‖ = 1) (hp : Apart P E) :
    mutualInfo Ω E P =
      mutualInfo (e.embed Ω) (ancilla (Fin n) H) (lift (Fin n) P) := by
  rw [mutual_swap hΩ hp.symm,e.mutual_record hΩ hp,
    mutual_swap ((e.embed.norm_map Ω).trans hΩ) (apart_ancilla _ _)]

theorem join_left (hΩ : ‖Ω‖ = 1) (hf : Apart F E) (hg : Apart (join E F) P) :
    mutualInfo Ω (join E F) P =
      mutualInfo (e.embed Ω) (join (lift (Fin n) F) (ancilla (Fin n) H)) (lift (Fin n) P) := by
  have hp := hg.symm.mono le_rfl (le_join_left _ _)
  have hu := hg.mono (le_join_right _ _) le_rfl
  rw [mutual_swap hΩ hg,e.mutual_join hΩ hp hf,
    mutual_swap ((e.embed.norm_map Ω).trans hΩ) (ampli_apart _ hu).symm]
  rfl

end RecordChart

theorem record_chain (hc : MatrixChains H) (hΩ : ‖Ω‖ = 1) (hF : Factor F)
    (hE : FiniteRecord E) (hf : Apart F E) (hg : Apart (join E F) P) :
    mutualInfo Ω (join E F) P =
      mutualInfo Ω E P + mutualInfo Ω F (join P E) - mutualInfo Ω F E := by
  obtain ⟨n,hn,⟨e⟩⟩ := hE
  let _ : NeZero n := ⟨hn⟩
  have hp := hg.symm.mono le_rfl (le_join_left _ _)
  have hu := hg.symm.mono le_rfl (le_join_right _ _)
  have h := hc n (e.embed Ω) ((e.embed.norm_map Ω).trans hΩ) (ancilla_factor n hΩ)
    (lift_factor (Fin n) hF) (apart_ancilla _ _).symm (apart_ancilla _ P) (lift_apart _ hu)
  rw [e.join_left hΩ hf hg,join_comm (lift (Fin n) F) (ancilla (Fin n) H),
    e.record_left hΩ hp,join_comm P E,e.mutual_join hΩ hf hp,e.mutual_record hΩ hf]
  exact h

theorem record_chain_swap (hc : MatrixChains H) (hΩ : ‖Ω‖ = 1) (hF : Factor F)
    (hE : FiniteRecord E) (hf : Apart F E) (hg : Apart (join E F) P) :
    mutualInfo Ω (join E F) P =
      mutualInfo Ω F P + mutualInfo Ω E (join P F) - mutualInfo Ω E F := by
  obtain ⟨n,hn,⟨e⟩⟩ := hE
  let _ : NeZero n := ⟨hn⟩
  have hp := hg.symm.mono le_rfl (le_join_left _ _)
  have hu := hg.symm.mono le_rfl (le_join_right _ _)
  rw [e.join_left hΩ hf hg,e.mutual_lift hΩ hf hp,e.record_left hΩ (hp.join_left hf),
    lift_join,e.record_left hΩ hf]
  exact hc n (e.embed Ω) ((e.embed.norm_map Ω).trans hΩ) (lift_factor (Fin n) hF)
    (ancilla_factor n hΩ) (apart_ancilla _ _) (lift_apart _ hu) (apart_ancilla _ P)

end UniqueCFT.Entropy.PulseWord.Algebra
end
