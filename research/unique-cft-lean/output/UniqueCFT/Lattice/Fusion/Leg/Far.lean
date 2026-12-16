module

public import UniqueCFT.Lattice.Fusion.Leg.Density
public import UniqueCFT.Lattice.Fusion.Leg.EvenShell
import IsingI.Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two magnetic normalizations contribute a geometric mean. A fixed
finite choice of shells bounds the loss from the inner normalization.
The source scale ratio then makes the outer normalization small enough
to pay for this loss. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density density_pos)
open Filter

theorem fixed_dilation (ν : CriticalState) {B : ℕ} (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {z : Site}, 0 < n → latticeRadius z ≤ B * n →
      density ν n ≤ K * spinCorrelation ν z := by
  obtain ⟨C,hC,h⟩ := IsingI.Interior.density_le_correlation ν
  refine ⟨(B:ℝ)^3*C,by positivity,?_⟩
  intro n z hn hz
  have hsub : box n ⊆ box (B*n) := fun _ hy =>
    mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hy).trans (Nat.le_mul_of_pos_left _ hB))
  have hχ : boxSusceptibility ν n ≤ boxSusceptibility ν (B*n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y
  calc
    density ν n ≤ boxSusceptibility ν (B*n) / (n:ℝ)^3 :=
      div_le_div_of_nonneg_right hχ (by positivity)
    _ = (B:ℝ)^3 * density ν (B*n) := by
      rw [density,Nat.cast_mul,mul_pow]
      field_simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (h _ (Nat.mul_pos hB hn) z (by omega)) (by positivity)

theorem eventually_density_shrink (ν : CriticalState) {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hr : Tendsto (fun j => (m j : ℝ) / n j) atTop atTop) :
    ∀ᶠ j in atTop, Real.sqrt (density ν (n j)) * Real.sqrt (density ν (m j)) ≤
      ε * density ν (n j) := by
  obtain ⟨L,hL⟩ := density_gap ν hε
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_ge_atTop ((L*L:ℕ):ℝ))] with j hj h
  have hp : 0 < (n j : ℝ) := Nat.cast_pos.mpr hj
  have hsep : L * (L * n j) ≤ m j := by
    rw [← mul_assoc]
    exact_mod_cast (le_div_iff₀ hp).mp h
  have hm := lt_of_lt_of_le (Nat.mul_pos hL.pos (Nat.mul_pos hL.pos hj)) hsep
  have h₁ := density_pos ν hj
  have h₂ := density_pos ν hm
  have hsmall := (div_le_iff₀ h₁).mp (hL.shrink hj hm hsep)
  rw [← Real.sqrt_mul h₁.le]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_left hsmall h₁.le).trans_eq (by ring)

theorem eventually_far (ν : CriticalState) {ε : ℝ} (hε : 0 < ε)
    {D : ℕ} (hd : 0 < D) (N : ℕ) {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hr : Tendsto (fun j => (m j : ℝ) / n j) atTop atTop) :
    ∀ᶠ j in atTop, ∀ i : Fin N, ∀ z ∈ evenShell (shellRadius (n j) D i),
      Real.sqrt (density ν (n j)) * Real.sqrt (density ν (m j)) / spinCorrelation ν z ≤ ε := by
  let B := 2 * (2*D)^N
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨K,hK,h⟩ := fixed_dilation ν hb
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    eventually_density_shrink ν (div_pos hε hK) hn hr] with j hj hj'
  intro i z hz
  have hbound : latticeRadius z ≤ B * n j := by
    refine (mem_evenShell.mp hz).2.1.trans ?_
    rw [shellRadius,mul_comm (n j),← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (Nat.mul_pos (by decide) hd) i.isLt))
  apply (div_le_iff₀ (spin_pos ν z)).mpr
  exact (hj'.trans (mul_le_mul_of_nonneg_left (h hj hbound) (by positivity))).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ hK.ne'])

end UniqueCFT.Fusion
end
