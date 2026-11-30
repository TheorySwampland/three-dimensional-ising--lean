module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice

/-! Cardinality and displacement sums for three-dimensional cubes. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The closed lattice cube of radius `r` has `2r + 1` sites per coordinate. -/
theorem box_card_cast (r : ℕ) : ((box r).card : ℝ) = (2 * (r : ℝ) + 1) ^ 3 := by
  have hinterval : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard : (box r).card = (2 * r + 1) ^ 3 := by simp [box, hinterval]
  exact_mod_cast hcard

private theorem add_mem_double_box {r : ℕ} {a b : Site} (ha : a ∈ box r) (hb : b ∈ box r) :
    a + b ∈ box (2 * r) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply, Nat.cast_mul,
    Nat.cast_ofNat] at ha hb ⊢
  intro i
  obtain ⟨hal, hau⟩ := ha i
  obtain ⟨hbl, hbu⟩ := hb i
  constructor <;> omega

/-- For each base site in the smaller cube, its translate by every displacement in that
cube contributes a term to the double sum over the larger cube. -/
theorem box_card_mul_sum_le_sum_pair_displacement (r : ℕ) (G : Site → ℝ)
    (hG : ∀ x, 0 ≤ G x) :
    ((box r).card : ℝ) * (∑ x ∈ box r, G x) ≤
      ∑ a ∈ box (2 * r), ∑ b ∈ box (2 * r), G (b - a) := by
  have hzero : (0 : Site) ∈ box r := by simp [box, Fintype.mem_piFinset]
  have hsubset : box r ⊆ box (2 * r) := fun a ha => by
    simpa only [zero_add] using add_mem_double_box hzero ha
  have hrow (a : Site) (ha : a ∈ box r) :
      (∑ x ∈ box r, G x) ≤ ∑ b ∈ box (2 * r), G (b - a) := by
    let shift : Site ↪ Site := ⟨fun x => x + a, fun _ _ h => add_right_cancel h⟩
    have hshift : (box r).map shift ⊆ box (2 * r) := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
      exact add_mem_double_box hx ha
    calc
      _ = ∑ b ∈ (box r).map shift, G (b - a) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun x _ => ?_
        change G x = G (x + a - a)
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hshift fun b _ _ => hG (b - a)
  calc
    _ = ∑ _a ∈ box r, ∑ x ∈ box r, G x := by simp
    _ ≤ ∑ a ∈ box r, ∑ b ∈ box (2 * r), G (b - a) := Finset.sum_le_sum hrow
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset fun a _ _ =>
      Finset.sum_nonneg fun b _ => hG (b - a)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
