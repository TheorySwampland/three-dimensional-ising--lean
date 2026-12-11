module

public import NonGaussianQFT.Energy.Form
public import NonGaussianQFT.Energy.TentCost
public import NonzeroQFT.SelectionInfrared
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedContactWitness

/-! The inverse energy of a discrete tent is comparable to its volume
divided by the susceptibility at the same radius. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- All the displacement rows of a tent fit inside a doubled cube. -/
private theorem cov_tent_row_le (ν : CriticalState) (r : ℕ) {x : Site}
    (hx : x ∈ (tent r).support) :
    (∑ y ∈ (tent r).support, tent r x * tent r y * spinCorrelation ν (y - x)) ≤
      boxSusceptibility ν (2*r) := by
  let e : Site ↪ Site := ⟨fun y => y - x, fun _ _ h => sub_left_inj.mp h⟩
  have he : (tent r).support.map e ⊆ box (2*r) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    have ha := support_tent_subset r hx
    have hb := support_tent_subset r hy
    change y - x ∈ box (2*r)
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at ha hb ⊢
    intro i
    have := ha i
    have := hb i
    omega
  calc
    _ ≤ ∑ y ∈ (tent r).support, spinCorrelation ν (y - x) := by
      refine Finset.sum_le_sum fun y _ => mul_le_of_le_one_left (ν.spinCorrelation_nonneg _) ?_
      exact (mul_le_of_le_one_left (tent_nonneg _ _) (tent_le_one _ _)).trans (tent_le_one _ _)
    _ = ∑ z ∈ (tent r).support.map e, spinCorrelation ν z := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg he fun y _ _ => ν.spinCorrelation_nonneg y

private theorem cov_tent_le (ν : CriticalState) {r : ℕ} (hr : 0 < r) :
    cov ν (tent r) (tent r) ≤ 27 * (r : ℝ)^3 * boxSusceptibility ν (2*r) := by
  have hcard : ((tent r).support.card : ℝ) ≤ 27 * (r : ℝ)^3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (support_tent_subset r))).trans ?_
    rw [box_card_cast, show (27 : ℝ) = 3^3 by norm_num, ← mul_pow]
    gcongr
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [cov_eq]
  calc
    _ ≤ ∑ _ ∈ (tent r).support, boxSusceptibility ν (2*r) :=
      Finset.sum_le_sum fun _ hx => cov_tent_row_le ν r hx
    _ = ((tent r).support.card : ℝ) * boxSusceptibility ν (2*r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (ν.boxSusceptibility_pos _).le

namespace HasEnergyBound

variable {ν : CriticalState} (h : HasEnergyBound ν)
include h

/-- The upper bound only uses the one-scale energy comparison. -/
theorem exists_tent_energy_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s →
      energy ν (tent s) ≤ C * ((s : ℝ)^3 / boxSusceptibility ν s) := by
  obtain ⟨A, hA, hbound⟩ := h.upper
  refine ⟨162 * A, by positivity, ?_⟩
  intro s hs
  calc
    _ ≤ _ := hbound s hs (tent s)
    _ ≤ A * (81 * ((s : ℝ)^3 + (s : ℝ)^2 * s)) / boxSusceptibility ν s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_tent_le s s hs) hA.le)
        (ν.boxSusceptibility_pos _).le
    _ = _ := by ring

/-- Duality against the tent itself gives the matching lower bound. -/
theorem exists_tent_energy_bounds (hir : SelectionSlidingInfrared ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s →
      c * ((s : ℝ)^3 / boxSusceptibility ν s) ≤ energy ν (tent s) ∧
      energy ν (tent s) ≤ C * ((s : ℝ)^3 / boxSusceptibility ν s) := by
  obtain ⟨K, hK, hslide⟩ := hir
  obtain ⟨C, hC, hbound⟩ := h.exists_tent_energy_upper
  refine ⟨1 / (64^2 * 27 * 4 * K), by positivity, C, hC, ?_⟩
  intro s hs
  refine ⟨?_, hbound _ hs⟩
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hχ := ν.boxSusceptibility_pos s
  have hd : boxSusceptibility ν (2*s) ≤ 4 * K * boxSusceptibility ν s := by
    have h2 := hslide (2*s) s hs (by omega)
    push_cast at h2
    field_simp at h2
    linarith
  have hsq : ((s : ℝ)^3 / 64)^2 ≤
      (27 * (s : ℝ)^3 * (4 * K * boxSusceptibility ν s)) * energy ν (tent s) := by
    calc
      _ ≤ dot (tent s) (tent s)^2 := pow_le_pow_left₀ (by positivity) (dot_tent_lower s hs) 2
      _ ≤ _ := h.dot_sq_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((cov_tent_le ν hs).trans (mul_le_mul_of_nonneg_left hd (by positivity)))
        (energy_nonneg _ _)
  field_simp at hsq ⊢
  linarith

end HasEnergyBound
end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
