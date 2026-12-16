module

public import UniqueCFT.Entropy.Curve.CopyChain
public import UniqueCFT.Entropy.Curve.CopyUnitary
public import UniqueCFT.Entropy.Curve.RecordApprox
public import UniqueCFT.Entropy.Curve.RecordChannel
public import UniqueCFT.Entropy.Pulse.Hull

/-! A classical record in a quantum window detects at most the
inclusion charge of that window. Finite records are copied exactly
before taking the increasing family of classical tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification MeasureTheory Filter TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E B P Q : VonNeumannAlgebra H} {Ω : H}

theorem FiniteRecord.gain_le (he : FiniteRecord E) (hc : MatrixChains H) (hΩ : ‖Ω‖ = 1)
    (hb : Approximable B) (hi : E ≤ B) (hpq : P ≤ Q) (hq : Apart Q B) :
    ENNReal.ofReal (mutualInfo Ω E Q - mutualInfo Ω E P) ≤ chargeAt Ω P Q B := by
  obtain ⟨n,hn,⟨e⟩⟩ := he
  let _ : NeZero n := ⟨hn⟩
  have ht : ‖put (0 : Fin n) Ω‖ = 1 := (put_norm _ _).trans hΩ
  exact e.gain_le_of_copy hΩ (hc n _ ht) hi hb hpq hq e.control_star e.control_sq
    e.control_mem (e.control_put Ω)

theorem record_gain_le [SeparableSpace H] (hc : MatrixChains H) (hΩ : ‖Ω‖ = 1)
    (he : Apart E E) (hb : Approximable B) (hi : E ≤ B) (hpq : P ≤ Q) (hq : Apart Q B) :
    ENNReal.ofReal (mutualInfo Ω E Q - mutualInfo Ω E P) ≤ chargeAt Ω P Q B := by
  by_cases hf : FiniteInfo Ω E Q
  · obtain ⟨R,hr,hm,hh⟩ := finite_record_approx he
    have hu := limitHull.inner hh hm Ω
    have ha := hf.tendsto_inner_left hΩ (hq.mono le_rfl hi).symm hu
    have hp := (hf.mono hΩ le_rfl hpq).tendsto_inner_left hΩ (hq.mono hpq hi).symm hu
    exact le_of_tendsto' (ENNReal.tendsto_ofReal (ha.sub hp)) fun n =>
      (hr n).gain_le hc hΩ hb ((hm n).trans hi) hpq hq
  have hz : mutualInfo Ω E Q = 0 := integral_undef hf
  rw [hz,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (mutual_nonneg hΩ E P))]
  exact bot_le

end UniqueCFT.Entropy.PulseWord.Algebra
end
