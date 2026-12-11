module

public import NonGaussianQFT.Grid.TightShell
public import NonGaussianQFT.Grid.Mark
public import NonGaussianQFT.Grid.Limit
import NonGaussianQFT.Current.SurvivalVisit

/-! Uniform tightness of the vertex sets disclosed by fixed marks in a
pair of vacuum currents. A disclosed set reaching outside a box must hit
its next shell, and a hit costs at most a sum of squared correlations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

private theorem graph_vacancy_visit_le {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (g : Graph V E) {D W : Finset V} {z : V}
    (hw : W ⊆ D) (hz : z ∈ D) :
    (∑ U ∈ D.powerset with W ⊆ U, g.vacancy D W U * (if z ∈ U then (1 : ℝ) else 0)) ≤
      ∑ w ∈ W, g.corrIn D w z ^ 2 := by
  rw [g.vacancy_eq_two hw (fun U => if z ∈ U then 1 else 0)]
  calc
    _ ≤ g.two D 0 0 (fun n m => ∑ w ∈ W, if z ∈ g.root w n m then 1 else 0) /
        g.Z D 0 ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _))
      have hn (w : V) (_ : w ∈ W) : (0 : ℝ) ≤ if z ∈ g.root w n m then 1 else 0 := by
        split <;> norm_num
      dsimp only
      split
      · rename_i hreach
        obtain ⟨w, hw, hwz⟩ := g.mem_reached.mp hreach
        have hroot : z ∈ g.root w n m := hwz
        simpa only [hroot, ite_true] using Finset.single_le_sum hn hw
      · exact Finset.sum_nonneg hn
    _ = ∑ w ∈ W, g.two D 0 0 (fun n m => if z ∈ g.root w n m then 1 else 0) /
        g.Z D 0 ^ 2 := by
      simp only [Graph.two, Finset.mul_sum, ← Finset.sum_div]
      simp_rw [Finset.sum_comm (s := W)]
    _ = _ := Finset.sum_congr rfl fun w h => g.vacuum_visit (hw h) hz

/-- A disclosed vertex belongs to a vacuum component rooted at some mark.
The single-mark visit probabilities are exactly squared correlations. -/
theorem vacancy_visit_le {D W : Finset Site} (hw : W ⊆ D) (z : Site) :
    (∑ U ∈ D.powerset with W ⊆ U, vacancy D W U * (if z ∈ U then (1 : ℝ) else 0)) ≤
      ∑ w ∈ W, G D w z ^ 2 := by
  by_cases hz : z ∈ D
  · let z' : ↥D := ⟨z, hz⟩
    have hg := graph_vacancy_visit_le (graph D) (inside_mono D hw)
      (show z' ∈ inside D D from mem_inside.mpr hz)
    rw [sum_inside_powerset hw (Finset.Subset.refl D)] at hg
    refine le_trans (le_of_eq ?_) (hg.trans_eq ?_)
    · refine Finset.sum_congr rfl fun U hu => ?_
      obtain ⟨hU, hwU⟩ := Finset.mem_filter.mp hu
      rw [vacancy_inside hwU (Finset.mem_powerset.mp hU) (Finset.Subset.refl D)]
      simp only [mem_inside, z']
    · refine Finset.sum_bij (fun w _ => w.val) (fun _ h => mem_inside.mp h)
        (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · exact fun w h => ⟨⟨w, hw h⟩, mem_inside.mpr h, rfl⟩
      · intro w _
        rw [corrIn_inside (Finset.Subset.refl D)]
  · rw [Finset.sum_eq_zero]
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · intro U hU
      have h : z ∉ U := fun h => hz (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h)
      rw [ite_eq_right h, mul_zero]

/-- If the next shell is absent, every nearest-neighbor bond within `U`
has both endpoints on the same side of the box boundary. -/
private theorem bond_closed_of_disjoint_shell {U : Finset Site} {m : ℕ}
    (hu : Disjoint U (susceptibilityShell (m+1))) (e : ↥(bonds U)) :
    (graph U).left e ∈ inside U (box m) ↔ (graph U).right e ∈ inside U (box m) := by
  have step (x y : Site) (hy : y ∈ U) (hadj : ∀ i, |x i - y i| ≤ 1)
      (hx : x ∈ box m) : y ∈ box m := by
    by_contra hout
    apply Finset.disjoint_left.mp hu hy
    rw [susceptibilityShell, Nat.add_sub_cancel]
    refine Finset.mem_sdiff.mpr ⟨?_, hout⟩
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
    intro i
    have := hx i
    have := abs_le.mp (hadj i)
    omega
  have he (i : Fin 3) : |e.val.1 i - boxBondTarget e.val i| ≤ 1 := by
    simp only [boxBondTarget, Pi.add_apply, Pi.single_apply, abs_le]
    split <;> omega
  obtain ⟨hl, hr⟩ := mem_bonds.mp e.property
  simp only [mem_inside, left_val, right_val]
  exact ⟨step _ _ hr he, step _ _ hl (fun i => (abs_sub_comm _ _).trans_le (he i))⟩

/-- A nonzero marked block extending outside the box has to meet its next shell. -/
theorem block_eq_zero_of_disjoint_shell {U W : Finset Site} {m : ℕ}
    (hw : W ⊆ box m) (hout : ¬ U ⊆ box m) (hu : Disjoint U (susceptibilityShell (m+1))) :
    block U W = 0 := by
  have hne (A : Finset ↥(bonds U)) :
      (graph U).reached A (inside U W) ≠ Finset.univ := by
    intro h
    have hs := (graph U).reached_min (U := A) (inside_mono U hw)
      (fun e _ => bond_closed_of_disjoint_shell hu e)
    rw [h] at hs
    exact hout fun z hz => mem_inside.mp (hs (Finset.mem_univ (⟨z, hz⟩ : ↥U)))
  simp only [block, Graph.markBlock, Graph.two, ite_eq_right (hne _), mul_zero,
    Finset.sum_const_zero]

/-- Uniform in the ambient domain, the probability of leaving a box is
bounded by the infinite-volume bubble mass on its next shell. -/
theorem vacancy_tail_le (ν : CriticalState) {D W : Finset Site} {m : ℕ}
    (hw : W ⊆ box m) (hd : W ⊆ D) :
    (∑ U ∈ D.powerset with W ⊆ U, vacancy D W U * (if U ⊆ box m then (0 : ℝ) else 1)) ≤
      ∑ w ∈ W, ∑ z ∈ susceptibilityShell (m+1), spinCorrelation ν (z - w)^2 := by
  have hpoint (U : Finset Site) : vacancy D W U * (if U ⊆ box m then (0 : ℝ) else 1) ≤
      ∑ z ∈ susceptibilityShell (m+1), vacancy D W U * (if z ∈ U then (1 : ℝ) else 0) := by
    have hn (z : Site) (_ : z ∈ susceptibilityShell (m+1)) :
        0 ≤ vacancy D W U * (if z ∈ U then (1 : ℝ) else 0) :=
      mul_nonneg (vacancy_nonneg _ _ _) (by split <;> norm_num)
    by_cases hu : U ⊆ box m
    · rw [ite_eq_left hu, mul_zero]
      exact Finset.sum_nonneg hn
    by_cases hs : Disjoint U (susceptibilityShell (m+1))
    · simp [vacancy, block_eq_zero_of_disjoint_shell hw hu hs]
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp hs
    rw [ite_eq_right hu]
    simpa only [hz, ite_true] using Finset.single_le_sum hn hz'
  refine (Finset.sum_le_sum (fun U _ => hpoint U)).trans ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => (vacancy_visit_le hd z).trans ?_
  exact Finset.sum_le_sum fun w _ =>
    pow_le_pow_left₀ (G_nonneg _ _ _) (G_le_spinCorrelation ν D w z) 2

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
