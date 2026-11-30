module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
public import NonzeroQFT.ContactWickMass

/-! Counting pairs of nearby sites inside a lattice box. -/

@[expose] public section
namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit

private theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 3 := by
  have h : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp [box, h]

private theorem card_near_le {r : ℕ} (m : ℕ) (x : ↥(box r)) :
    (@Finset.filter ↥(box r) (fun u => u.val - x.val ∈ box m)
      (fun _ => Classical.propDecidable _) Finset.univ).card ≤ (box m).card := by
  apply Finset.card_le_card_of_injOn (fun u : ↥(box r) => u.val - x.val)
  · intro u hu
    exact ((@Finset.mem_filter ↥(box r) (fun v => v.val - x.val ∈ box m)
      (fun _ => Classical.propDecidable _) Finset.univ u).mp hu).2
  · intro u _ v _ h
    apply Subtype.ext
    simpa only [sub_add_cancel] using congrArg (fun y : Site => y + x.val) h

private theorem pairMass_le_of_row_bound {r : ℕ} {q : ↥(box r) → ↥(box r) → ℝ} {c : ℝ}
    (hrow : ∀ x, (∑ y, q x y) ≤ c) : pairMass q ≤ ((box r).card : ℝ) * c := by
  calc
    _ ≤ ∑ _x : ↥(box r), c := Finset.sum_le_sum fun x _ => hrow x
    _ = _ := by simp [nsmul_eq_mul]

open scoped Classical in
private theorem crossPairMass_le_of_row_bound {V : Type*} [Fintype V] (near : V → V → Prop)
    (M : ℕ) {q : V → V → ℝ} {c : ℝ} (hq : ∀ x y, 0 ≤ q x y) (hc : 0 ≤ c)
    (hrow : ∀ x, (∑ y, q x y) ≤ c) (hcount : ∀ x, (Finset.univ.filter (near x)).card ≤ M) :
    crossPairMass q near ≤ (Fintype.card V : ℝ) * ((M : ℝ) * c ^ 2) := by
  let row (x : V) := ∑ y, q x y
  have hrow_nonneg (x : V) : 0 ≤ row x := Finset.sum_nonneg fun y _ => hq x y
  have hnear (x : V) :
      (∑ u : V, if near x u then row x * row u else 0) ≤ (M : ℝ) * c ^ 2 := by
    rw [← Finset.sum_filter (s := Finset.univ) (near x) (fun u => row x * row u)]
    calc
      _ ≤ ∑ _u ∈ Finset.univ.filter (near x), c ^ 2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [pow_two]
        exact mul_le_mul (hrow x) (hrow u) (hrow_nonneg u) hc
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcount x)) (sq_nonneg c)
  calc
    _ ≤ ∑ _x : V, (M : ℝ) * c ^ 2 := Finset.sum_le_sum fun x _ => hnear x
    _ = _ := by simp [nsmul_eq_mul]

/-- A cubic row bound controls the total pair mass and the cross-pair collision
mass at distance at most `m` on the reciprocal mesh `1/N`. -/
theorem box_pairMass_crossPairMass_le {R N m : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 ≤ K)
    {q : ↥(box (R * N)) → ↥(box (R * N)) → ℝ} (hq : ∀ x y, 0 ≤ q x y)
    (hrow : ∀ x, (∑ y, q x y) ≤ K / (N : ℝ) ^ 3) :
    pairMass q ≤ (2 * (R : ℝ) + 1) ^ 3 * K ∧
    crossPairMass q (fun x u => u.val - x.val ∈ box m) ≤
      (8 * (2 * (R : ℝ) + 1) ^ 3 * K ^ 2) * (((m : ℝ) + 1) / (N : ℝ)) ^ 3 := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let c := K / (N : ℝ) ^ 3
  have hc : 0 ≤ c := div_nonneg hK (by positivity)
  have hsize : ((box (R * N)).card : ℝ) ≤ ((2 * (R : ℝ) + 1) * N) ^ 3 := by
    rw [box_card]
    push_cast
    apply pow_le_pow_left₀ (by positivity) _ 3
    nlinarith only [hNge]
  have hlocal : ((box m).card : ℝ) ≤ (2 * ((m : ℝ) + 1)) ^ 3 := by
    rw [box_card]
    push_cast
    apply pow_le_pow_left₀ (by positivity) _ 3
    linarith
  constructor
  · calc
      _ ≤ ((box (R * N)).card : ℝ) * c := pairMass_le_of_row_bound hrow
      _ ≤ ((2 * (R : ℝ) + 1) * N) ^ 3 * c := mul_le_mul_of_nonneg_right hsize hc
      _ = _ := by
        dsimp only [c]
        field_simp
  · calc
      _ ≤ ((box (R * N)).card : ℝ) * (((box m).card : ℝ) * c ^ 2) := by
        simpa only [Fintype.card_coe] using
          crossPairMass_le_of_row_bound (V := ↥(box (R * N))) (q := q) (c := c)
            (fun x u => u.val - x.val ∈ box m) (box m).card hq hc hrow (card_near_le m)
      _ ≤ ((2 * (R : ℝ) + 1) * N) ^ 3 * ((2 * ((m : ℝ) + 1)) ^ 3 * c ^ 2) :=
        mul_le_mul hsize (mul_le_mul_of_nonneg_right hlocal (sq_nonneg c)) (by positivity)
          (by positivity)
      _ = _ := by
        dsimp only [c]
        field_simp [hNpos.ne']
        ring

end NonzeroQFT
