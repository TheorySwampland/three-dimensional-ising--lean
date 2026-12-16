module

public import IsingI.Shape.Estimate
public import IsingI.Shape.Geometry

/-! A single-scale criterion for comparability to the least pairing.
The scale of the most distant point does not enter the bubble assumption. -/

@[expose] public section
noncomputable section
namespace IsingI.Shape

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open BoxHit

/-- The same constant works whenever the bubble estimate holds at the
radius of the three nearer labels. -/
theorem ordered_comparison (ν : CriticalState) {C : ℝ} (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, Ordered z →
      (∑ x ∈ box (R z), spinCorrelation ν x ^ 2) ≤
        C * boxSusceptibility ν (R z) ^ 2 / (R z : ℝ)^3 →
      c * minPair ν z ≤ spinDeficit ν z / 2 ∧ spinDeficit ν z / 2 ≤ minPair ν z := by
  obtain ⟨l, u, hl, hu, hwin⟩ := exists_window ν
  let c := l ^ 8 / (9 * C * u ^ 4) / (2 * 216 ^ 2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro z hz hb
  obtain ⟨S, hcard, hdiam, hlo, hhi⟩ := hwin z hz
  have h := lower_on_window ν z hC hl hu hb hcard hdiam hlo hhi
  constructor
  · calc
      _ ≤ c * (216 ^ 2 * (density ν (R z) * density ν (T z))) :=
        mul_le_mul_of_nonneg_left (minPair_le ν hz) hc.le
      _ = l ^ 8 / (9 * C * u ^ 4) * (density ν (R z) * density ν (T z)) / 2 := by
        unfold c
        ring
      _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)
  · linarith only [spinDeficit_le_minPair ν z]

end IsingI.Shape
end
