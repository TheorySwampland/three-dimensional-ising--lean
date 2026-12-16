module

public import UniqueCFT.Entropy.Curve.RecordChannel
public import UniqueCFT.Entropy.Curve.RecordLimit
public import UniqueCFT.Entropy.Curve.CopyChain
public import UniqueCFT.Entropy.Curve.CopyUnitary
import Mathlib.Tactic.Linarith

/-! Replacing part of a test by a classical record can only reduce
the gain between nested partners. The finite test is first split
off, then the classical part is copied using a pure matrix register. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification Filter TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B E F P Q : VonNeumannAlgebra H}

theorem gain_with_finite_record (hc : MatrixChains H) (v : Vacuum Ω)
    (hf : Factor F) (hb : Approximable B) (hfb : Apart F B)
    (he : FiniteRecord E) (hi : E ≤ B) (hpq : P ≤ Q) (hd : Apart Q (join F B)) :
    ENNReal.ofReal (mutualInfo Ω (join E F) Q - mutualInfo Ω (join E F) P) ≤
      chargeAt Ω P Q (join F B) := by
  have hd' : Apart (join E F) Q :=
    hd.symm.mono (join_le.mpr ⟨hi.trans (le_join_right _ _),le_join_left _ _⟩) le_rfl
  have hfe := hfb.mono le_rfl hi
  have hq := record_chain_swap hc v.unit hf he hfe hd'
  have hp := record_chain_swap hc v.unit hf he hfe (hd'.mono le_rfl hpq)
  have hm : mutualInfo Ω (join E F) Q - mutualInfo Ω (join E F) P =
      (mutualInfo Ω F Q - mutualInfo Ω F P) +
      (mutualInfo Ω E (join Q F) - mutualInfo Ω E (join P F)) := by linarith only [hq,hp]
  have h₁ := hd.mono le_rfl (le_join_left _ _)
  have h₂ := hd.mono le_rfl (le_join_right _ _)
  rw [hm,v.recovery.split v.unit v.finite (adjoins Ω) hpq h₁ h₂ hfb hf.approximable hb]
  refine ENNReal.ofReal_add_le.trans (add_le_add (change_le hf le_rfl _ _ _) ?_)
  obtain ⟨n,hn,⟨e⟩⟩ := he
  let : NeZero n := ⟨hn⟩
  exact e.gain_le_of_copy v.unit (hc n _ (by rw [put_norm,v.unit])) hi hb
    (join_mono hpq le_rfl) (h₂.join_left hfb)
    e.control_star e.control_sq e.control_mem (e.control_put Ω)

theorem gain_with_record [SeparableSpace H] (hc : MatrixChains H) (v : Vacuum Ω)
    (ha : Approximable A) (hb : Approximable B) (hab : Apart A B)
    (he : Apart E E) (hi : E ≤ B) (hpq : P ≤ Q) (hd : Apart Q (join A B))
    (hf : FiniteInfo Ω (join A B) Q) :
    ENNReal.ofReal (mutualInfo Ω (join A E) Q - mutualInfo Ω (join A E) P) ≤
      chargeAt Ω P Q (join A B) := by
  obtain ⟨S,hs⟩ := ha
  obtain ⟨R,hr,hm,hh⟩ := finite_record_approx he
  rw [join_comm A E]
  have hk : join E A ≤ join A B :=
    join_le.mpr ⟨hi.trans (le_join_right _ _),le_join_left _ _⟩
  have hx := limitHull.inner (limitHull.adjoin hh A)
    (fun n => join_mono (hm n) le_rfl) Ω
  have h₁ := (hf.mono v.unit hk le_rfl).tendsto_inner_left v.unit
    (hd.symm.mono hk le_rfl) hx
  have h₂ := (hf.mono v.unit hk hpq).tendsto_inner_left v.unit (hd.symm.mono hk hpq) hx
  apply le_of_tendsto' (ENNReal.tendsto_ofReal (h₁.sub h₂))
  intro n
  have hk' := (join_mono (hm n) (le_refl A)).trans hk
  have hy := hs.adjoin (R n) Ω
  have h₃ := (hf.mono v.unit hk' le_rfl).tendsto_inner_left v.unit
    (hd.symm.mono hk' le_rfl) hy
  have h₄ := (hf.mono v.unit hk' hpq).tendsto_inner_left v.unit (hd.symm.mono hk' hpq) hy
  apply le_of_tendsto' (ENNReal.tendsto_ofReal (h₃.sub h₄))
  intro m
  have hu := join_mono (hs.subset m) (le_refl B)
  exact (gain_with_finite_record hc v (hs.factor m) hb (hab.mono (hs.subset m) le_rfl)
    (hr n) ((hm n).trans hi) hpq (hd.mono le_rfl hu)).trans (chargeAt_mono _ _ _ hu)

end UniqueCFT.Entropy.PulseWord.Algebra
end
