module

public import NonzeroQFT.SelectionMirrorBalance
public import NonzeroQFT.SelectionMirrorCount
public import NonzeroQFT.SelectionGibbs
public import NonzeroQFT.SelectionSymmetry

/-! Comparison with a cube of comparable correlations using integer site mirrors. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

private theorem le_of_coordinate_updates (G : Site → ℝ) (x y : Site)
    (h : ∀ (w : Site) (i : Fin 3), w i = x i → G w ≤ G (Function.update w i (y i))) :
    G x ≤ G y := by
  let w (s : Finset (Fin 3)) : Site := fun i => if i ∈ s then y i else x i
  have hs (s : Finset (Fin 3)) : G x ≤ G (w s) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have he : Function.update (w s) i (y i) = w (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [w]
        · simp [w, hj]
      rw [← he]
      exact ih.trans (h (w s) i (by simp [w, hi]))
  simpa [w] using hs Finset.univ

/-- After moving a maximal coordinate to the first axis and reflecting its signs,
all coordinates are nonnegative and the first coordinate equals the lattice radius. -/
private theorem exists_positive_max_first (ν : CriticalState) (x : Site) :
    ∃ z : Site, spinCorrelation ν x ≤ spinCorrelation ν z ∧
      z 0 = (latticeRadius x : ℤ) ∧ ∀ i, 0 ≤ z i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j => (x j).natAbs)
  let w : Site := fun j => x (Equiv.swap 0 i j)
  let z : Site := fun j => |w j|
  refine ⟨z, ?_, ?_, fun j => abs_nonneg _⟩
  · calc
      _ = spinCorrelation ν w := (ν.spinCorrelation_swap x i).symm
      _ ≤ spinCorrelation ν z := by
        apply le_of_coordinate_updates
        intro u j hj
        change spinCorrelation ν u ≤ spinCorrelation ν (Function.update u j |w j|)
        rw [← hj]
        by_cases h : 0 ≤ u j
        · simp [abs_of_nonneg h]
        · rw [abs_of_neg (lt_of_not_ge h), ν.spinCorrelation_reflect]
  · simp only [z, w, Equiv.swap_apply_left, latticeRadius, hi, Int.natCast_natAbs]

/-- Coordinate mirrors can decrease a nonnegative coordinate by any even number,
including a decrease to zero. -/
private theorem SiteMirrorComparison.le_of_even_shrink {ν : CriticalState}
    (m : SiteMirrorComparison ν) (x y : Site)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ x i ∧ (x i - y i) % 2 = 0) :
    spinCorrelation ν x ≤ spinCorrelation ν y := by
  apply le_of_coordinate_updates
  intro w i hi
  obtain ⟨ha, hb, hc⟩ := hy i
  let k := (w i + y i) / 2
  have hk : 2*k - w i = y i := by dsimp [k]; omega
  simpa only [hk] using m.coordinate w i k (by dsimp [k]; omega) (by dsimp [k]; omega)

private theorem mem_radius_box (x : Site) : x ∈ box (latticeRadius x) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  rw [← Int.natCast_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i))

/-- An affine diagonal mirror redistributes a long displacement among three coordinates.
Coordinate mirrors then compare it with a cubic number of sites of the same parities. -/
theorem SiteMirrorComparison.boxAverage {ν : CriticalState} (m : SiteMirrorComparison ν) :
    HasBoxAverageBound ν := by
  refine ⟨32768, by norm_num, ?_⟩
  intro x hr
  let r := latticeRadius x
  let G := spinCorrelation ν
  have hx : 0 ≤ G x := ν.spinCorrelation_nonneg x
  have havg : (r : ℝ)^3 * G x ≤ 32768 * boxSusceptibility ν r := by
    by_cases hlarge : 32 ≤ r
    · obtain ⟨z, hxz, hz, hpos⟩ := exists_positive_max_first ν x
      obtain ⟨u, hzu, hu⟩ := m.exists_balanced z hz hpos
      obtain ⟨A, hcard, hsub, hy⟩ := exists_parity_cube hlarge u hu
      have hmass : (A.card : ℝ) * G x ≤ boxSusceptibility ν r := by
        calc
          _ = ∑ _y ∈ A, G x := by simp
          _ ≤ ∑ y ∈ A, G y := Finset.sum_le_sum fun y h =>
            hxz.trans (hzu.trans (m.le_of_even_shrink u y (hy y h)))
          _ ≤ boxSusceptibility ν r := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun y _ _ => ν.spinCorrelation_nonneg y)
      have hcount : (r : ℝ)^3 ≤ (A.card : ℝ) * 32768 :=
        (div_le_iff₀ (by norm_num)).mp hcard
      calc
        _ ≤ ((A.card : ℝ) * 32768) * G x := mul_le_mul_of_nonneg_right hcount hx
        _ = 32768 * ((A.card : ℝ) * G x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by norm_num)
    · have hmass : G x ≤ boxSusceptibility ν r := Finset.single_le_sum
        (fun y _ => ν.spinCorrelation_nonneg y) (mem_radius_box x)
      have hsmall : (r : ℝ) ≤ 32 := by exact_mod_cast (by omega : r ≤ 32)
      have hcube : (r : ℝ)^3 ≤ 32768 := by
        calc
          _ ≤ (32 : ℝ)^3 := by gcongr
          _ = _ := by norm_num
      exact (mul_le_mul_of_nonneg_right hcube hx).trans
        (mul_le_mul_of_nonneg_left hmass (by norm_num))
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hr) 3)).mpr
  change G x * (r : ℝ)^3 ≤ 32768 * boxSusceptibility ν r
  rwa [mul_comm (G x)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
