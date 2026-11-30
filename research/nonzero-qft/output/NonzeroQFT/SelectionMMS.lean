module

public import NonzeroQFT.SelectionInput

/-! The Messager–Miracle-Solé comparison controls a point correlation by a box average. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- The maximum absolute coordinate of a lattice displacement. -/
def latticeRadius (x : Site) : ℕ := Finset.univ.sup fun i => (x i).natAbs

theorem latticeRadius_cast (x : Site) : (latticeRadius x : ℝ) = ‖latticePoint 1 x‖ := by
  have hc (i : Fin 3) : ((x i).natAbs : ℝ) = ‖latticePoint 1 x i‖ := by
    simp [latticePoint, Nat.cast_natAbs, Real.norm_eq_abs]
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => (x i).natAbs)
    rw [latticeRadius, hi, hc]
    exact norm_le_pi_norm _ i
  · apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro i
    rw [← hc i]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i))

@[simp] theorem latticeRadius_eq_zero {x : Site} : latticeRadius x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hle : (x i).natAbs ≤ latticeRadius x :=
      Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
    simpa [h] using hle
  · rintro rfl
    simp [latticeRadius]

/-- The axial correlation at nonnegative integer distance. -/
def axialCorrelation (ν : CriticalState) (k : ℕ) : ℝ :=
  spinCorrelation ν (Pi.single 0 (k : ℤ))

/-- Axial monotonicity and the two MMS comparisons in Duminil-Copin–Panis,
arXiv:2404.05700v2, footnote 1 preceding equation (1.6), citing Messager–Miracle-Solé
and Aizenman–Duminil-Copin, Proposition 5.1. -/
structure SelectionMMS (ν : CriticalState) : Prop where
  antitone : Antitone (axialCorrelation ν)
  lower : ∀ x : Site, axialCorrelation ν (∑ i, (x i).natAbs) ≤ spinCorrelation ν x
  upper : ∀ x : Site, spinCorrelation ν x ≤ axialCorrelation ν (latticeRadius x)

/-- The cube of radius ⌊r/3⌋ lies in the ℓ¹-ball of radius r. The smaller cube
has at least r³/27 sites, each having correlation at least the one at x. -/
theorem SelectionMMS.radial_bound {ν : CriticalState} (m : SelectionMMS ν)
    (hG : ∀ x, 0 ≤ spinCorrelation ν x) (x : Site) (hr : 0 < latticeRadius x) :
    spinCorrelation ν x ≤ 27 * boxSusceptibility ν (latticeRadius x) /
      (latticeRadius x : ℝ)^3 := by
  let r := latticeRadius x
  let k := r / 3
  have hk : k = r / 3 := rfl
  have hs (y : Site) (hy : y ∈ box k) : (∑ i, (y i).natAbs) ≤ r := by
    calc
      _ ≤ ∑ _i : Fin 3, k := by
        apply Finset.sum_le_sum
        intro i _
        have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
        rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
        exact hi
      _ ≤ r := by simp; omega
  have havg : ((box k).card : ℝ) * spinCorrelation ν x ≤ boxSusceptibility ν r := by
    calc
      _ = ∑ _y ∈ box k, spinCorrelation ν x := by simp
      _ ≤ ∑ y ∈ box k, spinCorrelation ν y := by
        exact Finset.sum_le_sum fun y hy =>
          (m.upper x).trans ((m.antitone (hs y hy)).trans (m.lower y))
      _ ≤ boxSusceptibility ν r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ fun y _ _ => hG y
        intro y hy
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
        intro i
        have hi := hy i
        omega
  have hside : r ≤ 3*(2*k+1) := by omega
  have hcard : (box k).card = (2*k+1)^3 := by
    have hi : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2*k+1 := by
      rw [Int.card_Icc]
      omega
    simp [box, hi]
  have hsize : (r : ℝ)^3 ≤ 27 * ((box k).card : ℝ) := by
    have hside' : (r : ℝ) ≤ 3*((2*k+1 : ℕ) : ℝ) := by exact_mod_cast hside
    calc
      _ ≤ (3 * ((2*k+1 : ℕ) : ℝ))^3 := by gcongr
      _ = _ := by rw [hcard, Nat.cast_pow]; ring
  have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  apply (le_div_iff₀ (pow_pos hp 3)).mpr
  calc
    _ ≤ spinCorrelation ν x * (27 * ((box k).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsize (hG x)
    _ = 27 * (((box k).card : ℝ) * spinCorrelation ν x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left havg (by norm_num)

/-- Pointwise control of the spin correlation by its average over a centered box. -/
def HasBoxAverageBound (ν : CriticalState) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x : Site, 0 < latticeRadius x →
    spinCorrelation ν x ≤ K * boxSusceptibility ν (latticeRadius x) / (latticeRadius x : ℝ)^3

theorem SelectionMMS.boxAverage {ν : CriticalState} (m : SelectionMMS ν)
    (hG : ∀ x, 0 ≤ spinCorrelation ν x) : HasBoxAverageBound ν :=
  ⟨27, by norm_num, m.radial_bound hG⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
