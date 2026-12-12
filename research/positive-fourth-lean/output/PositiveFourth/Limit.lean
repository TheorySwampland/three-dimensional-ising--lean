module

public import PositiveFourth.Bound
public import PositiveFourth.Deficit
public import PositiveFourth.Selection

/-! Pass the window estimate to the same field law for all windows. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

variable {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}

/-- The coefficient is uniform over windows. The variance on the left can
be arbitrarily small and is allowed to depend on the test. -/
theorem BubbleScales.window_bound (hs : BubbleScales ν N) (ht : FourthTangent ν N μ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : NormalizationProbe, SmallWindow p →
      0 < mixedMoment μ (fun _ : Fin 2 => p.test) ∧
      mixedMoment μ (fun _ : Fin 2 => p.test) ^ 4 ≤
        M * fourthDeficit μ (fun _ => p.test) := by
  obtain ⟨K, hK, hnorm⟩ := ν.exists_susceptibility_le_normalization_sq 1
  obtain ⟨C, hC, hb⟩ := hs.bound
  let M := 9 * 27 * C * (27 * K)^2
  refine ⟨M, by unfold M; positivity, fun p hp => ?_⟩
  have hpos : 0 < mixedMoment μ (fun _ : Fin 2 => p.test) := by
    simpa only [mixedMoment, Fin.prod_const] using
      ht.tangent.probe_secondMoment_pos ht.moments p
  have h₂ := (ht.moments 2 (fun _ => p.test)).2.2
  have hD := ht.moments.tendsto_fourthDeficit (fun _ => p.test)
  refine ⟨hpos, le_of_tendsto_of_tendsto (h₂.pow 4) (hD.const_mul M) ?_⟩
  filter_upwards [h₂.eventually_const_lt hpos] with j hj
  have hn : 0 < N j := (by decide : 0 < 2).trans_le (hs.two_le j)
  rw [fourthDeficit_const]
  exact hp.variance_pow_four_le ν.hasFourthCumulantBound hn hK hC
    (by simpa only [one_mul] using hnorm (N j) hn) (hb j) hj

/-- Strictness is deduced separately for each test after taking the limit. -/
theorem BubbleScales.window_pos (hs : BubbleScales ν N) (ht : FourthTangent ν N μ)
    {p : NormalizationProbe} (hp : SmallWindow p) :
    0 < fourthDeficit μ (fun _ => p.test) := by
  obtain ⟨M, hM, h⟩ := hs.window_bound ht
  obtain ⟨hv, hle⟩ := h p hp
  exact pos_of_mul_pos_right ((pow_pos hv 4).trans_le hle) hM.le

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
