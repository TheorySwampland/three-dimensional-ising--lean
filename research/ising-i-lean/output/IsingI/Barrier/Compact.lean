module

public import IsingI.Barrier.Optimum
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# A uniform compact box for the separator minimization

The all-minus configuration witnesses coercivity. This bound is uniform
throughout the closed box of permitted coupling matrices.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Set
open scoped Classical

variable {V : Type*} [Fintype V]
variable {J K : V → V → ℝ} {H b : V → ℝ}

private theorem hamiltonian_le (hK : K ∈ Icc 0 J) (hH : 0 ≤ H) (σ : V → Bool) :
    hamiltonian K H σ ≤ (∑ i, ∑ j, J i j) + ∑ i, H i := by
  apply add_le_add
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have he : sgn (σ i) * sgn (σ j) ≤ 1 := by
      cases σ i <;> cases σ j <;> norm_num [sgn]
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (hK.1 i j) he).trans (hK.2 i j)
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hH i) (sgn_le_one _)

private theorem uniform_bound (J : V → V → ℝ) (hH : 0 ≤ H) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ K ∈ Icc 0 J, ∀ b : V → ℝ, 0 ≤ b →
      P K (H - b) ≤ P K H → ∀ i, b i ≤ R := by
  let C := ∑ _σ : V → Bool, Real.exp ((∑ i, ∑ j, J i j) + ∑ i, H i)
  refine ⟨max 0 (Real.log C + ∑ i, H i), le_max_left _ _, ?_⟩
  intro K hK b hb hP i
  have hlog : part K (H - b) ≤ part K H :=
    (Real.log_le_log_iff (part_pos K _) (part_pos K _)).mp
      ((sub_le_sub_iff_right (Real.log (part K 0))).mp hP)
  have hupper : part K H ≤ C :=
    Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr (hamiltonian_le hK hH σ)
  have hlow : mass K (H - b) (fun _ => false) ≤ part K (H - b) :=
    Finset.single_le_sum (fun σ _ => (mass_pos K (H - b) σ).le) (Finset.mem_univ _)
  have he := Real.log_le_log (mass_pos K (H - b) (fun _ => false))
    (hlow.trans (hlog.trans hupper))
  simp only [mass, Real.log_exp, hamiltonian, sgn, Bool.false_eq_true, ↓reduceIte,
    mul_neg_one, neg_neg, Pi.sub_apply, neg_sub, Finset.sum_sub_distrib] at he
  have hbi : b i ≤ ∑ j, b j :=
    Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
  have hk : 0 ≤ ∑ i, ∑ j, K i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK.1 i j
  exact le_max_of_le_right (by linarith)

/-- All minimizers in this common box are unrestricted optima on the
nonnegative separator cone, even at the boundary of the coupling box. -/
theorem exists_compact_box (J : V → V → ℝ) (hH : 0 ≤ H) (F : Set V) :
    ∃ B : Set (V → ℝ), IsCompact B ∧ B.Nonempty ∧
      ∀ K ∈ Icc 0 J, ∀ b ∈ B, IsMinOn (fun x => P K (H - x)) B b →
        Optimum K H F b := by
  obtain ⟨R, hR, hbound⟩ := uniform_bound J hH
  let B := Icc (0 : V → ℝ) (fun i => if i ∈ F then R else 0)
  have hz : (0 : V → ℝ) ∈ B := by
    refine ⟨le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ F <;> simp [hi, hR]
  refine ⟨B, isCompact_Icc, ⟨0, hz⟩, ?_⟩
  intro K hK b hb hmin
  have hb' : b ∈ cone F := by
    refine ⟨hb.1, fun i hi => le_antisymm ?_ (hb.1 i)⟩
    simpa only [ite_eq_right hi] using hb.2 i
  apply optimum_of_min hb'
  intro c hc
  change P K (H - b) ≤ P K (H - c)
  by_cases hle : P K (H - c) ≤ P K H
  · apply hmin
    refine ⟨hc.1, fun i => ?_⟩
    by_cases hi : i ∈ F
    · simpa only [ite_eq_left hi] using hbound K hK c hc.1 hle i
    simp [hi, hc.2 i hi]
  have he : P K (H - b) ≤ P K H := by
    simpa only [sub_zero] using (show P K (H - b) ≤ P K (H - 0) from hmin hz)
  exact he.trans (le_of_not_ge hle)

end IsingI.Barrier
