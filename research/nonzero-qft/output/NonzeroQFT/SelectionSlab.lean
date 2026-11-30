module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice

/-! A positive axial slab captures at least one sixth of the cubic annulus mass. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- The positive time slab of the cube outside its half-radius inner cube. -/
def selectionSlab (N : ℕ) : Finset Site :=
  (box N).filter fun x => ((N / 2 : ℕ) : ℤ) < x 0

private def positiveSlab (N : ℕ) (i : Fin 3) : Finset Site :=
  (box N).filter fun x => ((N / 2 : ℕ) : ℤ) < x i

private def negativeSlab (N : ℕ) (i : Fin 3) : Finset Site :=
  (box N).filter fun x => x i < -((N / 2 : ℕ) : ℤ)

private theorem mem_box_iff_coordinate {N : ℕ} {x : Site} :
    x ∈ box N ↔ ∀ i, -(N : ℤ) ≤ x i ∧ x i ≤ N := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem sum_positiveSlab_eq (N : ℕ) (G : Site → ℝ) (i : Fin 3)
    (hswap : ∀ x (j : Fin 3), G (fun k => x (Equiv.swap 0 j k)) = G x) :
    (∑ x ∈ positiveSlab N i, G x) = ∑ x ∈ selectionSlab N, G x := by
  let swap : Site → Site := fun x j => x (Equiv.swap 0 i j)
  have hbox (x : Site) (hx : x ∈ box N) : swap x ∈ box N :=
    mem_box_iff_coordinate.mpr fun j => mem_box_iff_coordinate.mp hx (Equiv.swap 0 i j)
  have hinv (x : Site) : swap (swap x) = x := by
    funext j
    simp only [swap, Equiv.swap_apply_self]
  refine Finset.sum_nbij' swap swap ?_ ?_ (fun x _ => hinv x) (fun x _ => hinv x)
    (fun x _ => (hswap x i).symm)
  · intro x hx
    simp only [positiveSlab, Finset.mem_filter] at hx
    simp only [selectionSlab, Finset.mem_filter, swap, Equiv.swap_apply_left]
    exact ⟨hbox x hx.1, hx.2⟩
  · intro x hx
    simp only [selectionSlab, Finset.mem_filter] at hx
    simp only [positiveSlab, Finset.mem_filter, swap, Equiv.swap_apply_right]
    exact ⟨hbox x hx.1, hx.2⟩

private theorem sum_negativeSlab_eq (N : ℕ) (G : Site → ℝ) (i : Fin 3)
    (hneg : ∀ x (j : Fin 3), G (Function.update x j (-x j)) = G x) :
    (∑ x ∈ negativeSlab N i, G x) = ∑ x ∈ positiveSlab N i, G x := by
  let flip : Site → Site := fun x => Function.update x i (-x i)
  have hbox (x : Site) (hx : x ∈ box N) : flip x ∈ box N := by
    apply mem_box_iff_coordinate.mpr
    intro j
    by_cases hji : j = i
    · subst j
      obtain ⟨hl, hu⟩ := mem_box_iff_coordinate.mp hx i
      simp only [flip, Function.update_self]
      omega
    · simpa only [flip, Function.update_of_ne hji] using
        mem_box_iff_coordinate.mp hx j
  have hinv (x : Site) : flip (flip x) = x := by
    simp only [flip, Function.update_self, neg_neg, Function.update_idem,
      Function.update_eq_self]
  refine Finset.sum_nbij' flip flip ?_ ?_ (fun x _ => hinv x) (fun x _ => hinv x)
    (fun x _ => (hneg x i).symm)
  · intro x hx
    simp only [negativeSlab, Finset.mem_filter] at hx
    refine Finset.mem_filter.mpr ⟨hbox x hx.1, ?_⟩
    simp only [flip, Function.update_self]
    omega
  · intro x hx
    simp only [positiveSlab, Finset.mem_filter] at hx
    refine Finset.mem_filter.mpr ⟨hbox x hx.1, ?_⟩
    simp only [flip, Function.update_self]
    omega

private theorem sum_annulus_le_sum_slabs (N : ℕ) (G : Site → ℝ) (hG : ∀ x, 0 ≤ G x) :
    (∑ x ∈ box N \ box (N / 2), G x) ≤
      ∑ i : Fin 3, ((∑ x ∈ positiveSlab N i, G x) + ∑ x ∈ negativeSlab N i, G x) := by
  let mass (x : Site) (i : Fin 3) : ℝ :=
    (if ((N / 2 : ℕ) : ℤ) < x i then G x else 0) +
      (if x i < -((N / 2 : ℕ) : ℤ) then G x else 0)
  have hterm (x : Site) (p : Prop) [Decidable p] : 0 ≤ (if p then G x else 0) := by
    split
    · exact hG x
    · exact le_rfl
  have hmass (x : Site) (i : Fin 3) : 0 ≤ mass x i :=
    add_nonneg (hterm x _) (hterm x _)
  simp only [positiveSlab, negativeSlab, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  change _ ≤ ∑ x ∈ box N, ∑ i : Fin 3, mass x i
  calc
    _ ≤ ∑ x ∈ box N \ box (N / 2), ∑ i : Fin 3, mass x i := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨_, hx⟩ := Finset.mem_sdiff.mp hx
      have hface : ∃ i : Fin 3, ((N / 2 : ℕ) : ℤ) < x i ∨ x i < -((N / 2 : ℕ) : ℤ) := by
        by_contra h
        simp only [not_exists, not_or, not_lt] at h
        exact hx (mem_box_iff_coordinate.mpr fun i => ⟨(h i).2, (h i).1⟩)
      obtain ⟨i, hi⟩ := hface
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => hmass x j) (Finset.mem_univ i))
      rcases hi with hi | hi
      · simpa only [mass, ite_eq_left hi] using
          le_add_of_nonneg_right (hterm x (x i < -((N / 2 : ℕ) : ℤ)))
      · simpa only [mass, ite_eq_left hi] using
          le_add_of_nonneg_left (hterm x (((N / 2 : ℕ) : ℤ) < x i))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun x _ _ => Finset.sum_nonneg fun i _ => hmass x i)

/-- Under coordinate swaps and coordinate sign changes, the mass in the annulus between the
cube and its half-radius subcube is at most six times the mass in the positive time slab. -/
theorem box_sub_half_sum_le_six_mul_selectionSlab_sum (N : ℕ) (G : Site → ℝ)
    (hG : ∀ x, 0 ≤ G x)
    (hswap : ∀ x (i : Fin 3), G (fun j => x (Equiv.swap 0 i j)) = G x)
    (hneg : ∀ x (i : Fin 3), G (Function.update x i (-x i)) = G x) :
    (∑ x ∈ box N, G x) - (∑ x ∈ box (N / 2), G x) ≤
      6 * ∑ x ∈ selectionSlab N, G x := by
  have hsub : box (N / 2) ⊆ box N := by
    intro x hx
    apply mem_box_iff_coordinate.mpr
    intro i
    obtain ⟨hl, hu⟩ := mem_box_iff_coordinate.mp hx i
    have hN : ((N / 2 : ℕ) : ℤ) ≤ N := Int.ofNat_le.mpr (Nat.div_le_self N 2)
    omega
  rw [← Finset.sum_sdiff_eq_sub hsub]
  have h := sum_annulus_le_sum_slabs N G hG
  simp_rw [sum_negativeSlab_eq N G _ hneg, sum_positiveSlab_eq N G _ hswap] at h
  norm_num [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, ← two_mul, ← mul_assoc] at h
  exact h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
