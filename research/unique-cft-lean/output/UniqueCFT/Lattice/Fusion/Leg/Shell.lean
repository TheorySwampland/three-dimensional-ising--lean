module

public import UniqueCFT.Lattice.Fusion.Leg.Reverse
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedContactWitness
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Scale.Ratio
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uniform shell sampling. The average of the same-shell two-visit
cost is bounded by the susceptibility at four times the shell radius.
It is important that the diagonal terms are retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D hiding box
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (box spinCorrelation latticeRadius mem_box_iff_latticeRadius_le boxSusceptibility box_card_cast)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (spinCorrelation_nonneg selectionMMS hasEnergyBound boxSusceptibility_pos)

def shell (s : ℕ) : Finset Site := (box (2*s)).filter fun z => s ≤ latticeRadius z

def shellRadius (n D i : ℕ) : ℕ := n * (2*D)^(i+1)

variable {s n D i j : ℕ} {z w : Site}

theorem mem_shell : z ∈ shell s ↔ s ≤ latticeRadius z ∧ latticeRadius z ≤ 2*s := by
  rw [shell,Finset.mem_filter,mem_box_iff_latticeRadius_le,and_comm]

theorem shell_card (s : ℕ) : (s:ℝ)^3 ≤ ((shell s).card : ℝ) := by
  have hs : box s ⊆ box (2*s) :=
    fun _ h => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp h).trans (by omega))
  have ht : box (2*s) \ box s ⊆ shell s := by
    intro x hx
    rw [Finset.mem_sdiff,mem_box_iff_latticeRadius_le,mem_box_iff_latticeRadius_le] at hx
    exact mem_shell.mpr ⟨(not_le.mp hx.2).le,hx.1⟩
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card ht))
  rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs),
    box_card_cast,box_card_cast]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) s,sq_nonneg (s:ℝ),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 3]

theorem shell_nonempty (hs : 0 < s) : (shell s).Nonempty :=
  Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((pow_pos (Nat.cast_pos.mpr hs) 3).trans_le (shell_card s)))

theorem shellRadius_pos (hn : 0 < n) (hd : 0 < D) (i : ℕ) :
    0 < shellRadius n D i :=
  Nat.mul_pos hn (pow_pos (Nat.mul_pos (by decide) hd) _)

theorem shellRadius_gap (n : ℕ) (hd : 0 < D) (hij : i < j) :
    2*D * shellRadius n D i ≤ shellRadius n D j := by
  rw [shellRadius,shellRadius,mul_left_comm,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem shell_distance (hd : 0 < D) (hij : i < j)
    (hz : z ∈ shell (shellRadius n D i)) (hw : w ∈ shell (shellRadius n D j)) :
    D * latticeRadius z ≤ latticeRadius w := by
  apply (Nat.mul_le_mul_left D (mem_shell.mp hz).2).trans
  rw [← mul_assoc,mul_comm D 2]
  exact (shellRadius_gap n hd hij).trans (mem_shell.mp hw).1

theorem shell_diameter (hz : z ∈ shell s) (hw : w ∈ shell s) :
    w-z ∈ box (4*s) := by
  have h := IsingI.Harnack.radius_triangle w 0 z
  rw [IsingI.Harnack.radius_symm 0 z,sub_zero,sub_zero] at h
  exact mem_box_iff_latticeRadius_le.mpr (h.trans
    ((Nat.add_le_add (mem_shell.mp hw).2 (mem_shell.mp hz).2).trans (by omega)))

theorem shell_row (ν : CriticalState) (hz : z ∈ shell s) :
    (∑ w ∈ shell s, spinCorrelation ν (w-z)) ≤ boxSusceptibility ν (4*s) := by
  rw [← Finset.sum_image (f := spinCorrelation ν) (g := fun y => y-z) (s := shell s)
    (by intro i _ j _ h; simpa using h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => spinCorrelation_nonneg ν w)
  intro y hy
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
  exact shell_diameter hz hw

/-- Pointwise bound on each normalized row. -/
theorem shell_normalized_row (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ z ∈ shell s,
      (∑ w ∈ shell s, spinCorrelation ν (w-z) / spinCorrelation ν w) ≤
        C * (shell s).card := by
  obtain ⟨K,hK,h⟩ := (hasEnergyBound ν).exists_susceptibility_le_spinCorrelation (selectionMMS ν)
  refine ⟨K * 64,by positivity,?_⟩
  intro s hs z hz
  have hp : 0 < 4*s := by omega
  have hχ := boxSusceptibility_pos ν (4*s)
  apply (mul_le_mul_iff_right₀ hχ).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ w ∈ shell s, (K * ((4*s:ℕ):ℝ)^3) * spinCorrelation ν (w-z) := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hmem : w ∈ box (4*s) := mem_box_iff_latticeRadius_le.mpr
        ((mem_shell.mp hw).2.trans (by omega))
      have he := mul_le_mul_of_nonneg_right (h _ hp w hmem)
        (div_nonneg (spinCorrelation_nonneg ν (w-z)) (spin_pos ν w).le)
      rwa [mul_assoc (K * _),mul_div_cancel₀ _ (spin_pos ν w).ne'] at he
    _ ≤ K * ((4*s:ℕ):ℝ)^3 * boxSusceptibility ν (4*s) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (shell_row ν hz) (by positivity)
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hχ.le
      push_cast
      rw [mul_pow,← mul_assoc]
      norm_num
      exact mul_le_mul_of_nonneg_left (shell_card s) (by positivity)

theorem shell_average (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s →
      (∑ z ∈ shell s, ∑ w ∈ shell s, spinCorrelation ν (w-z) / spinCorrelation ν w) ≤
        C * ((shell s).card : ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := shell_normalized_row ν
  refine ⟨C,hC,fun s hs => (Finset.sum_le_sum (h s hs)).trans_eq ?_⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

end UniqueCFT.Fusion
end
