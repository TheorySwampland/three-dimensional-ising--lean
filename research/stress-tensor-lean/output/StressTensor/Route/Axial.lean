module
public import StressTensor.Route.Diagonal
import NonzeroQFT.BalancedLowerActual

/-! Transfer both ends of the diagonal-mirror comparison to the critical
infinite-volume free state. The comparison constant is fixed before the
state, separation, and bond length are chosen. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (criticalBeta_pos)
open scoped Topology

def axialPair (ν : CriticalState) (N M : ℤ) (h k : ℕ) : ℝ :=
  ∫ σ, J h (axis N) σ * J k (axis M) σ ∂ν.val.toMeasure

theorem axialPair_comm (ν : CriticalState) (N M : ℤ) (h k : ℕ) :
    axialPair ν N M h k = axialPair ν M N k h := by
  unfold axialPair
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem tendsto_axialAvg (ν : CriticalState) (N M : ℤ) (h k : ℕ) :
    Tendsto (fun R : ℕ => axialAvg criticalBeta N (axial R M k) h) atTop
      (𝓝 (axialPair ν N M h k)) := by
  simpa only [axialAvg, axial, avg, neg_mul_neg, axialPair] using tendsto_J_pair ν h k (axis N) (axis M)

namespace Rule

variable (r : Rule criticalBeta) (ν : CriticalState) {N M : ℤ} {h k j : ℕ}

theorem axial_single (hne : N ≠ M) (hpos : 0 < h) (hj : j ≤ 1) (k : ℕ) :
    Comparison (r.diagonalRate ^ h) (axialPair ν N M h k) (axialPair ν N M j k) := by
  apply Comparison.limit (tendsto_axialAvg ν N M h k) (tendsto_axialAvg ν N M j k)
  filter_upwards [eventually_ge_atTop N.natAbs, eventually_ge_atTop M.natAbs,
    eventually_ge_atTop h, eventually_ge_atTop k] with R hN hM hh hk
  exact r.diagonal_chain hN hh hpos hj (axial_away hne.symm hM hk (hpos.trans_le hh))

theorem axial_double (hne : N ≠ M) (hpos : 0 < h) (hj : j ≤ 1) :
    Comparison (r.diagonalRate ^ (2 * h)) (axialPair ν N M h h) (axialPair ν N M j j) := by
  have h1 := r.axial_single ν hne hpos hj h
  have h2 := r.axial_single ν hne.symm hpos hj j
  rw [axialPair_comm ν M N h j, axialPair_comm ν M N j j] at h2
  rw [two_mul, pow_add]
  exact h1.trans h2

end Rule

/-- Both endpoints may be changed independently, including when the
other endpoint is itself the nearest-neighbor difference. -/
theorem diagonal_comparison :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (ν : CriticalState) (N M : ℤ), N ≠ M →
      ∀ (h j : ℕ), 0 < h → j ≤ 1 →
        (∀ k, Comparison (c ^ h) (axialPair ν N M h k) (axialPair ν N M j k)) ∧
        Comparison (c ^ (2 * h)) (axialPair ν N M h h) (axialPair ν N M j j) := by
  obtain ⟨r⟩ := Rule.exists_rule (β := criticalBeta) criticalBeta_pos
  exact ⟨r.diagonalRate, r.diagonalRate_pos, r.diagonalRate_lt,
    fun ν _ _ hne _ _ hp hj => ⟨r.axial_single ν hne hp hj, r.axial_double ν hne hp hj⟩⟩

theorem axial_nonneg (ν : CriticalState) {N M : ℤ} (hne : N ≠ M) (h k : ℕ) :
    0 ≤ axialPair ν N M h k := by
  obtain ⟨_,_,_,ht⟩ := diagonal_comparison
  rcases Nat.eq_zero_or_pos h with rfl | hp
  · exact ((ht ν N M hne 1 0 one_pos zero_le_one).1 k).right
  exact ((ht ν N M hne h 0 hp zero_le_one).1 k).left

/-- The lower comparison for fixed.md (9) uses exactly the symmetrized
nearest-neighbor bond difference in the challenge. -/
theorem compare (ν : CriticalState) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (h N : ℕ), 0 < h → 0 < N →
      0 ≤ c ^ (2 * h) * (∫ σ, J h 0 σ * J h (Pi.single 2 (N : ℤ)) σ ∂ν.val.toMeasure) ∧
      c ^ (2 * h) * (∫ σ, J h 0 σ * J h (Pi.single 2 (N : ℤ)) σ ∂ν.val.toMeasure) ≤
        shearCorrelation ν N := by
  obtain ⟨c,hc,hc',ht⟩ := diagonal_comparison
  refine ⟨c,hc,hc',fun h N hp hn => ?_⟩
  have hne : (0 : ℤ) ≠ (N : ℤ) := by omega
  have H := (ht ν 0 N hne h 0 hp zero_le_one).2
  have ha : axis 0 = 0 := by simp [axis]
  simp only [axialPair, ha] at H
  exact
    And.intro (mul_nonneg H.rate H.left) H.lower

end StressTensor.Route
end
