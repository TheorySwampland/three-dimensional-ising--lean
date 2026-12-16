module

public import UniqueCFT.Conformal.Radial.ShellPartial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shell decay in lattice box units. The first k/40 layers occupy a
ball of radius at most k/4, so the prediction at k/2 is uniformly small. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {Δ : ℝ} (hcf : IsConformalField μ Δ)
    {f : ℕ → Ambient μ}

private theorem box_lower {i k : ℕ} (h : i < k/40) :
    10*((i:ℝ)+1) ≤ (k:ℝ)/4 := by
  have hh : (i+1)*40 ≤ k := by omega
  have he : ((i:ℝ)+1)*40 ≤ (k:ℝ) := by exact_mod_cast hh
  linarith

private theorem box_upper {i k : ℕ} (h : k/40 ≤ i) :
    (k:ℝ)/4 ≤ 10*((i:ℝ)+1) := by
  have hh : k ≤ (i+1)*40 := by omega
  have he : (k:ℝ) ≤ ((i:ℝ)+1)*40 := by exact_mod_cast hh
  linarith

private theorem box_power {k : ℕ} (h : 0 < k) (N : ℕ) :
    (1+(k:ℝ))^N * (((k:ℝ)/4)^N)⁻¹ ≤ (8:ℝ)^N := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h
  rw [← div_eq_mul_inv,← div_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)) _

include hμ in
theorem shell_box (hf : ∀ j : ℕ, f j ∈ localSpace μ (inside (10*((j:ℝ)+1))))
    (ha : ∀ N : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^N * ‖f j‖))
    (hz : ∀ d : ℝ, 0 ≤ d → HasCoordinate hcf.1 d (∑' j, f j) 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ᵐ ω ∂μ.toMeasure,
      (1+(k:ℝ))^N * |((sphereAt μ 0 ((k:ℝ)/2)).starProjection
        (∑ j ∈ Finset.range (k/40), f j)) ω| ≤ C := by
  let r := fun j : ℕ => 10*((j:ℝ)+1)
  have hr (j : ℕ) : 1 ≤ r j := by unfold r; linarith only [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨B,hB,hb⟩ := shell_partial hμ hcf N
  have hs : Summable (fun j => r j^N * ‖f j‖) := by
    simpa only [r,mul_pow,add_comm (1:ℝ),mul_assoc] using (ha N).mul_left (10^N)
  let D := B * (∑' j, r j^N * ‖f j‖)
  have hD : 0 ≤ D :=
    mul_nonneg hB (tsum_nonneg fun j =>
      mul_nonneg (pow_nonneg (zero_le_one.trans (hr j)) N) (norm_nonneg _))
  have hC : 0 ≤ (8:ℝ)^N*D := by positivity
  refine ⟨8^N*D,hC,fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    rw [Nat.zero_div,Finset.range_zero,Finset.sum_empty,map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ.toMeasure] with ω he
    rw [he,Pi.zero_apply,abs_zero,mul_zero]
    exact hC
  have h := hb hr hf hs (fun d hd _ => hz d hd) (k/40) ((k:ℝ)/4) (by positivity)
    (fun _ h => box_lower h) (fun _ h => box_upper h)
  rw [show 2*((k:ℝ)/4) = (k:ℝ)/2 by ring] at h
  filter_upwards [h] with ω hω
  refine (mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ (1+(k:ℝ))^N)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (box_power hk N) hD

end UniqueCFT.Radial
end
