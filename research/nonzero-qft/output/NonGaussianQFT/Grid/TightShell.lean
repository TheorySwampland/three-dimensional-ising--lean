module

public import NonGaussianQFT.Lattice
public import NonzeroQFT.BalancedSusceptibility
import NonzeroQFT.SelectionSusceptibility

/-! If the squared susceptibility fails to gain any power over volume,
the bubble mass on each distant lattice shell tends to zero, even when
viewed from a fixed finite set of sites. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter
open scoped Topology

/-- Failure of the power gain gives the exponent `3 + 1/2` as an upper
envelope. Squaring the box-average estimate gives decay of order `r^(-5/2)`. -/
private theorem exists_spin_sq_le (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, 0 < latticeRadius x →
      spinCorrelation ν x ^ 2 ≤
        C / ((latticeRadius x : ℝ)^2 * Real.sqrt (latticeRadius x)) := by
  have hn : ¬ ∀ B : ℝ, ∃ n : ℕ,
      B < boxSusceptibility ν n ^ 2 / (n : ℝ) ^ (3 + 1/2 : ℝ) :=
    fun hb => h ⟨1/2, by norm_num, by norm_num, hb⟩
  push Not at hn
  obtain ⟨B, hb⟩ := hn
  obtain ⟨K, hK, hk⟩ := ν.boxAverageBound
  refine ⟨K^2 * max B 0, by positivity, ?_⟩
  intro x hx
  let r := (latticeRadius x : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr hx
  have hχ : boxSusceptibility ν (latticeRadius x)^2 ≤ max B 0 * (r^3 * Real.sqrt r) := by
    have hh := (hb (latticeRadius x)).trans (le_max_left B 0)
    rw [Real.rpow_add hr, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at hh
    exact (div_le_iff₀ (by positivity : 0 < r^3 * Real.sqrt r)).mp hh
  calc
    _ ≤ (K * boxSusceptibility ν (latticeRadius x) / r^3)^2 :=
      pow_le_pow_left₀ (ν.spinCorrelation_nonneg x) (hk x hx) _
    _ ≤ K^2 * (max B 0 * (r^3 * Real.sqrt r)) / (r^3)^2 := by
      rw [div_pow, mul_pow]
      gcongr
    _ = K^2 * max B 0 / (r^2 * Real.sqrt r) := by
      field_simp
      rw [Real.sq_sqrt hr.le]

private theorem radius_le_sub_add (z w : Site) :
    latticeRadius z ≤ latticeRadius (z - w) + latticeRadius w := by
  refine Finset.sup_le_iff.mpr fun i hi => ?_
  have h₁ : (z i - w i).natAbs ≤ latticeRadius (z - w) :=
    Finset.le_sup (f := fun j => ((z - w) j).natAbs) hi
  have h₂ : (w i).natAbs ≤ latticeRadius w := Finset.le_sup (f := fun j => (w j).natAbs) hi
  omega

/-- The growth of a shell is quadratic. For a fixed base site, all its
displacements to the shell eventually have at least half the shell radius. -/
theorem tendsto_shell_spin_sq (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (w : Site) :
    Tendsto (fun m => ∑ z ∈ susceptibilityShell (m+1), spinCorrelation ν (z - w)^2)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := exists_spin_sq_le ν h
  have ht : Tendsto (fun m : ℕ => (((m+1 : ℕ) : ℝ) / 2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_div_const (by norm_num)
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    ((tendsto_const_nhds (x := 104 * C)).div_atTop (Real.tendsto_sqrt_atTop.comp ht))
  filter_upwards [eventually_ge_atTop (2 * latticeRadius w)] with m hm
  let n := ((m+1 : ℕ) : ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ m+1 by omega)
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hcard : ((susceptibilityShell (m+1)).card : ℝ) ≤ 26 * n^2 := by
    rw [card_susceptibilityShell_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    change 24 * n^2 + 2 ≤ 26 * n^2
    nlinarith only [one_le_pow₀ (n := 2) hn]
  calc
    _ ≤ ∑ _z ∈ susceptibilityShell (m+1), C / ((n/2)^2 * Real.sqrt (n/2)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hr := mem_susceptibilityShell_succ_iff.mp hz
      have htri := radius_le_sub_add z w
      have hl : n / 2 ≤ (latticeRadius (z - w) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        unfold n
        exact_mod_cast (show m + 1 ≤ latticeRadius (z-w) * 2 by omega)
      refine (hc _ (by omega)).trans ?_
      gcongr
    _ = ((susceptibilityShell (m+1)).card : ℝ) * (C / ((n/2)^2 * Real.sqrt (n/2))) := by simp
    _ ≤ (26 * n^2) * (C / ((n/2)^2 * Real.sqrt (n/2))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 104 * C / Real.sqrt (n/2) := by field_simp; ring

/-- The same estimate holds for the union bound over finitely many marks. -/
theorem tendsto_shell_bubble (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (W : Finset Site) :
    Tendsto (fun m => ∑ w ∈ W, ∑ z ∈ susceptibilityShell (m+1), spinCorrelation ν (z - w)^2)
      atTop (𝓝 0) := by
  simpa using tendsto_finsetSum W fun w _ => tendsto_shell_spin_sq ν h w

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
