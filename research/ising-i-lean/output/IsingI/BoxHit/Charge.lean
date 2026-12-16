module

public import IsingI.BoxHit.Definition
public import NonGaussianQFT.Annulus.Block
import NonGaussianQFT.Annulus.Mass
import NonGaussianQFT.Annulus.BudgetShell
import NonGaussianQFT.Sliding.Actual

/-!
# Cost of marking the outer half of a prefix

One factor of the squared correlation is paid for by the sliding bound
from the box scale. The other has bounded mass against the shell tent.
The innermost marked shell is still exponentially farther from the box
than the final observed shell.
-/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- Normalized cost of a single mark when the observed box has radius `r`. -/
def cost (ν : CriticalState) (r : ℕ) (x w : Site) : ℝ :=
  spinCorrelation ν (w - x) ^ 2 / density ν r

theorem cost_nonneg (ν : CriticalState) {r : ℕ} (hr : 0 < r) (x w : Site) :
    0 ≤ cost ν r x w :=
  div_nonneg (sq_nonneg _) (density_pos ν hr).le

/-- The experiment using exactly the first `m` shells of the prefix. -/
def marks (ν : CriticalState) (d t N m : ℕ) (x : Site) : Mark :=
  block ν x (fun j => rad d t N (j + 1)) m

theorem marks_zero (ν : CriticalState) (d t N : ℕ) (x : Site) :
    marks ν d t N 0 x = Mark.fixed ∅ := rfl

theorem marks_succ (ν : CriticalState) (d t N m : ℕ) (x : Site) :
    marks ν d t N (m + 1) x =
      (marks ν d t N m x).union (step ν x (rad d t N (m + 1))) := rfl

private theorem exists_shell_charge (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ r u : ℕ, 0 < r → r ≤ u → ∀ x : Site,
      (step ν x u).charge (cost ν r x) ≤ C * ((r : ℝ) / u) := by
  obtain ⟨A, hA, hmass⟩ := exists_mass_upper ν
  obtain ⟨K, hK, hout⟩ :=
    ν.selectionMMS.exists_spinCorrelation_outer ν.selectionSlidingInfrared
  refine ⟨A * K, by positivity, ?_⟩
  intro r u hr hru x
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hu := hr.trans_le hru
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hχ := ν.boxSusceptibility_pos r
  have hq := density_pos ν hr
  have hcost (w : Site) (hw : w ∈ sites x u) :
      cost ν r x w ≤ spinCorrelation ν (w - x) * (K * ((r : ℝ) / u)) := by
    have hd := (radius_sites hw).1
    have hc : spinCorrelation ν (w - x) / density ν r ≤ K * ((r : ℝ) / u) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hq hu', mul_comm _ (u : ℝ)]
      calc
        _ ≤ (latticeRadius (w - x) : ℝ) * spinCorrelation ν (w - x) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (ν.spinCorrelation_nonneg _)
        _ ≤ K * (boxSusceptibility ν r / (r : ℝ)^2) := hout r hr _ (hru.trans hd)
        _ = _ := by unfold density; field_simp
    rw [cost, sq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hc (ν.spinCorrelation_nonneg _)
  refine (step_charge_le ν x u (cost ν r x) (cost_nonneg ν hr x)).trans ?_
  calc
    _ ≤ ∑ w ∈ sites x u, Annulus.weight ν x u w *
          (spinCorrelation ν (w - x) * (K * ((r : ℝ) / u))) :=
      Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (hcost w hw) (weight_nonneg _ _ _ _)
    _ = (∑ w ∈ sites x u, Annulus.weight ν x u w * spinCorrelation ν (w - x)) *
        (K * ((r : ℝ) / u)) := by simp only [Finset.sum_mul, mul_assoc]
    _ ≤ A * (K * ((r : ℝ) / u)) :=
      mul_le_mul_of_nonneg_right (hmass x u hu x) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private theorem prefix_gap {d t N k j : ℕ}
    (hd : 2 ≤ d) (hjk : j < k / 2) (hk : k ≤ N) :
    rad d t N k * (2 ^ (k / 2) * 2 ^ (k / 2)) ≤ rad d t N (j + 1) := by
  rw [← rad_mul (N := N) d t (show j + 1 ≤ k by omega) hk, ← pow_add]
  exact Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem prefix_separated {d t N k j : ℕ}
    (hd : 2 ≤ d) (hjk : j < k) (hk : k ≤ N) :
    128 * rad d t N (j + 1) ≤ rad d t N 0 := by
  rw [mul_comm, ← rad_mul (N := N) d t (show 0 ≤ j + 1 by omega) (show j + 1 ≤ N by omega)]
  refine Nat.mul_le_mul_left _ (le_trans (b := d^7) (Nat.pow_le_pow_left hd 7) ?_)
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Each marked site is on the positive side and outside the buffer. -/
theorem marks_support {ν : CriticalState} {d t N k m b : ℕ}
    (hd : 2 ≤ d) (ht : 0 < t) (hk : k ≤ N) (hm : m ≤ k)
    (hb : b ≤ rad d t N k) {i : Fin 3} {x : Site}
    (hx : (rad d t N 0 : ℤ) ≤ 4 * x i) :
    ∀ w ∈ (marks ν d t N m x).support, 0 < w i ∧ b ≤ latticeRadius (w - x) := by
  induction m with
  | zero => simp [marks_zero, Mark.support]
  | succ m ih =>
    rw [marks_succ, Mark.support_union]
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact ih (by omega) w hw
    have hw' := step_support _ _ _ hw
    have hs := rad_pos (by omega : 0 < d) ht N 0
    have hh : (rad d t N 0 : ℤ) ≤ 8 * w i :=
      height_sites_sub (z := 0) hx (prefix_separated (j := m) hd (by omega) hk)
        (by rw [latticeRadius_eq_zero.mpr rfl, mul_zero]; omega)
        (by simpa using hw')
    exact ⟨by omega, (hb.trans (rad_antitone (by omega) t N hm)).trans (radius_sites hw').1⟩

/-- The expected total cost of marking the first half is exponentially
small uniformly in the buffer ratio and the radius of the last shell. -/
theorem exists_charge_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ d t N k r : ℕ, 2 ≤ d → 0 < t → k ≤ N →
      0 < r → r ≤ rad d t N k → ∀ x : Site,
      (marks ν d t N (k / 2) x).charge (cost ν r x) ≤ C * (1/2 : ℝ)^(k/2) := by
  obtain ⟨C, hC, hshell⟩ := exists_shell_charge ν
  refine ⟨C, hC, ?_⟩
  intro d t N k r hd ht hk hr hrk x
  let p := (2 : ℝ)^(k/2)
  have hp : 0 < p := by unfold p; positivity
  have hstep (j : ℕ) (hj : j < k/2) :
      (step ν x (rad d t N (j + 1))).charge (cost ν r x) ≤ C * (1 / (p*p)) := by
    have hru := hrk.trans (rad_antitone (by omega) t N (show j + 1 ≤ k by omega))
    have hu : 0 < (rad d t N (j+1) : ℝ) := Nat.cast_pos.mpr (hr.trans_le hru)
    refine (hshell _ _ hr hru x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [div_le_div_iff₀ hu (by positivity), one_mul]
    unfold p
    exact_mod_cast (Nat.mul_le_mul_right _ hrk).trans (prefix_gap hd hj hk)
  have hsum (m : ℕ) (hm : m ≤ k/2) :
      (marks ν d t N m x).charge (cost ν r x) ≤ (m : ℝ) * (C * (1 / (p*p))) := by
    induction m with
    | zero => simp [marks_zero, Mark.charge]
    | succ m ih =>
      rw [marks_succ, Nat.cast_succ, add_mul, one_mul]
      exact (Mark.charge_union_le _ _ (cost_nonneg ν hr x)).trans
        (add_le_add (ih (by omega)) (hstep m hm))
  have hsize : ((k/2 : ℕ) : ℝ) ≤ p := by
    unfold p
    exact_mod_cast (Nat.lt_two_pow_self (n := k/2)).le
  refine (hsum _ le_rfl).trans ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans_eq ?_)
  rw [one_div_pow]
  change p * (C * (1 / (p*p))) = C * (1 / p)
  field_simp

end IsingI.BoxHit
end
