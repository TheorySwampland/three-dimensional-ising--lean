module

public import NonGaussianQFT.Sliding.Actual
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Scale.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reversed order of visits carries the ratio of the outer to the
inner heights. The sliding infrared estimate makes this ratio small at
uniformly separated scales without a scaling dimension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (spinCorrelation axialCorrelation latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (spinCorrelation_nonneg selectionMMS hasEnergyBound axial_sliding)

theorem spin_pos (ν : CriticalState) (u : Site) : 0 < spinCorrelation ν u :=
  (hasEnergyBound ν).spinCorrelation_pos (selectionMMS ν) u

theorem axial_lower_spin (ν : CriticalState) (u : Site) {s : ℕ} (hs : latticeRadius u ≤ s) :
    axialCorrelation ν (3*s) ≤ spinCorrelation ν u := by
  refine ((selectionMMS ν).antitone ?_).trans ((selectionMMS ν).lower u)
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => (u i).natAbs)
    s (fun i hi => (Finset.le_sup (f := fun j => (u j).natAbs) hi).trans hs)
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

/-- A quantitative factor for two different positions at separated
radii. The inner point can be the origin. -/
theorem outer_decay (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ), 0 < s → ∀ u v : Site, latticeRadius u ≤ s →
      3*s ≤ latticeRadius v →
      (latticeRadius v : ℝ) * spinCorrelation ν v ≤ C * s * spinCorrelation ν u := by
  obtain ⟨E,hE,he⟩ := axial_sliding ν
  refine ⟨E*3,by positivity,?_⟩
  intro s hs u v hu hv
  have h₁ := mul_le_mul_of_nonneg_left ((selectionMMS ν).upper v)
    (Nat.cast_nonneg (α := ℝ) (latticeRadius v))
  have h₂ := he (3*s) (by omega) _ hv
  have h₃ := mul_le_mul_of_nonneg_left (axial_lower_spin ν u hu)
    (show 0 ≤ E * ((3*s:ℕ):ℝ) by positivity)
  refine (h₁.trans h₂).trans ?_
  rw [← mul_assoc]
  apply h₃.trans_eq
  push_cast
  ring

theorem reverse_leg (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ u v : Site, 0 < latticeRadius u →
      D * latticeRadius u ≤ latticeRadius v → spinCorrelation ν v ≤ ε * spinCorrelation ν u := by
  obtain ⟨C,hC,h⟩ := outer_decay ν
  obtain ⟨D,hD⟩ := exists_nat_gt (max (3:ℝ) (C / ε))
  have hd : (3:ℕ) ≤ D := by exact_mod_cast ((le_max_left _ _).trans_lt hD).le
  have hδ := (div_le_iff₀ hε).mp ((le_max_right _ _).trans_lt hD).le
  refine ⟨D,by omega,?_⟩
  intro u v hu hv
  have ht := h _ hu u v le_rfl ((Nat.mul_le_mul_right _ hd).trans hv)
  have hp : 0 < (latticeRadius v : ℝ) :=
    Nat.cast_pos.mpr ((Nat.mul_pos (by omega) hu).trans_le hv)
  apply (mul_le_mul_iff_right₀ hp).mp
  apply ht.trans
  have hx : (D:ℝ) * (latticeRadius u : ℝ) ≤ latticeRadius v := by exact_mod_cast hv
  have hy : C * (latticeRadius u : ℝ) ≤ (latticeRadius v : ℝ) * ε :=
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) (latticeRadius u))).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hx hε.le)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy (spinCorrelation_nonneg ν u)

end UniqueCFT.Fusion
end
