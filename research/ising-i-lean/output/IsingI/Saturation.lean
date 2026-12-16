module

public import NonGaussianQFT.Cutoff.Residual

/-! Moving the center of a deficient prefix within the final radius. -/

@[expose] public section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- At a point with unsaturated fill, the broad tents retain every layer.
Their values dominate the scores of every center within the final radius,
so deficiency holds at all those centers simultaneously. -/
theorem prefixScore_lt_of_fill_ne (ν : CriticalState)
    {d t N n r : ℕ} {α : ℝ} {a x o : Site} {A : Finset Site}
    (hd : 2 ≤ d) (ht : 0 < t) (hn : 0 < n) (hnN : n ≤ N) (hr : r ≤ t)
    (hα : 0 < α) (hx : x ∈ (shift a (tent (rad d t N 0))).support)
    (ho : x - o ∈ box r)
    (hF : fill (shift a (tent (rad d t N 0))) (layer ν d t N n α a A)
      (α * (n : ℝ)) N x ≠ shift a (tent (rad d t N 0)) x) :
    prefixScore ν d t N N o A < α * (N : ℝ) := by
  have hbox : x ∈ Grid.translate a (box (rad d t N 0)) := by
    apply Grid.mem_translate.mpr
    apply support_tent_subset
    simpa only [Finsupp.mem_support_iff, shift_apply] using hx
  have hnear : latticeRadius (o - x) ≤ r := by
    apply mem_box_iff_latticeRadius_le.mp
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ho i)
    simp only [Pi.sub_apply] at hi ⊢
    omega
  have hlt : (∑ j ∈ Finset.range N, layer ν d t N n α a A j x) < α * (n : ℝ) := by
    exact lt_of_not_ge fun h => hF (fill_eq_of_le_sum (by positivity)
      (fun _ _ => layer_nonneg _ _ _ _ _ _ _ _ _ _) h)
  refine lt_of_le_of_lt ?_ (hlt.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnN) hα.le))
  refine Finset.sum_le_sum fun j hj => ?_
  have hjN := Finset.mem_range.mp hj
  rw [layer_eq_cover_of_sum_lt ν hd ht hα.le hbox hlt j hjN]
  have hjt : t ≤ rad d t N (j+1) := by
    simpa only [rad_last] using rad_antitone (d := d) (by omega) t N (Nat.succ_le_of_lt hjN)
  exact score_le_cover ν A (rad_pos (by omega) ht _ _)
    (sixteen_mul_rad_le hd t (Nat.succ_pos j) (Nat.succ_le_of_lt hjN)) hbox
    (hnear.trans (hr.trans hjt))

/-- Every box of radius at most the final radius containing a residual
site both meets the attached set and has deficient prefix score. -/
theorem hit_and_prefixScore_lt_of_residual (ν : CriticalState)
    {d t N n r : ℕ} {α : ℝ} {a x o : Site} {A : Finset Site}
    (hd : 2 ≤ d) (ht : 0 < t) (hn : 0 < n) (hnN : n ≤ N) (hr : r ≤ t)
    (hα : 0 < α)
    (hx : x ∈ (residual (shift a (tent (rad d t N 0))) (layer ν d t N n α a A)
      (α * (n : ℝ)) N A).support) (ho : x - o ∈ box r) :
    (A ∩ Grid.translate o (box r)).Nonempty ∧ prefixScore ν d t N N o A < α * (N : ℝ) := by
  obtain ⟨ha, hv, hF⟩ := mem_of_mem_support_residual hx
  exact ⟨⟨x, Finset.mem_inter.mpr ⟨ha, Grid.mem_translate.mpr ho⟩⟩,
    prefixScore_lt_of_fill_ne ν hd ht hn hnN hr hα hv ho hF⟩

end IsingI
