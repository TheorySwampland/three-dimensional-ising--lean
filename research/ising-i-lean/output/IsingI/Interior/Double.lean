module

public import IsingI.Interior.Fold
public import IsingI.Interior.Definition
import NonzeroQFT.BalancedSusceptibility

/-! Cutting the six outer faces in succession. Each application enlarges
the current rectangle to its symmetric double for the comparison, while
the estimate itself is for the original rectangle. -/

@[expose] public section
noncomputable section
namespace IsingI.Interior

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

theorem coord_le (z : Site) (i : Fin 3) : (z i).natAbs ≤ latticeRadius z :=
  Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)

private def rect (R : ℕ) (A : Finset (Fin 3)) : Finset Site :=
  (box (2 * R)).filter fun z => ∀ i ∈ A, (z i).natAbs ≤ R

variable {R : ℕ} {A : Finset (Fin 3)} {i : Fin 3} {x y z : Site}

private theorem mem_rect :
    z ∈ rect R A ↔ (∀ j, (z j).natAbs ≤ 2 * R) ∧ ∀ j ∈ A, (z j).natAbs ≤ R := by
  simp only [rect, Finset.mem_filter, mem_box_iff_latticeRadius_le, latticeRadius,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

private theorem mem_rect_of_le (hz : 2 * latticeRadius z ≤ R) : z ∈ rect R A :=
  mem_rect.mpr ⟨fun j => by have := coord_le z j; omega,
    fun j _ => by have := coord_le z j; omega⟩

private theorem update_rect (hz : z ∈ rect R A) {a : ℤ} (ha : a.natAbs ≤ R) :
    Function.update z i a ∈ rect R (insert i A) := by
  obtain ⟨h, h'⟩ := mem_rect.mp hz
  rw [mem_rect]
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      omega
    · simpa only [Function.update_of_ne hj] using h j
  · intro j hj
    by_cases hji : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne hji]
      exact h' j ((Finset.mem_insert.mp hj).resolve_left hji)

/-- Truncate one more coordinate to [−R,R]. The image of either endpoint
in either cutting plane is at least R away from the other endpoint. -/
private theorem cut_coordinate (ν : CriticalState) (R : ℕ) (A : Finset (Fin 3)) (i : Fin 3)
    (hx : 2 * latticeRadius x ≤ R) (hy : 2 * latticeRadius y ≤ R)
    {B : ℝ} (hB : ∀ u : Site, R ≤ latticeRadius u → spinCorrelation ν u ≤ B) :
    G (rect R A) x y ≤ G (rect R (insert i A)) x y + 2 * B := by
  let S := (rect R A).filter fun z => -(R : ℤ) ≤ z i
  have hsub : rect R (insert i A) ⊆ S := by
    intro z hz
    obtain ⟨h, h'⟩ := mem_rect.mp hz
    refine Finset.mem_filter.mpr ⟨mem_rect.mpr ⟨h, fun j hj => h' _ (Finset.mem_insert_of_mem hj)⟩,
      ?_⟩
    have := h' i (Finset.mem_insert_self _ _)
    omega
  have hxs : x ∈ rect R (insert i A) := mem_rect_of_le hx
  have hys : y ∈ rect R (insert i A) := mem_rect_of_le hy
  have hlow (z : Site) (hz : z ∈ S) : -(R : ℤ) - 1 < z i := by
    have := (Finset.mem_filter.mp hz).2
    omega
  have hhigh (z : Site) (hz : z ∈ rect R (insert i A)) : z i < (R : ℤ) + 1 := by
    have := (mem_rect.mp hz).2 i (Finset.mem_insert_self _ _)
    omega
  have hlo (z : Site) (hz : z ∈ rect R A) :
      z ∈ S ∨ z i = -(R : ℤ) - 1 ∨ Function.update z i (2 * (-(R : ℤ) - 1) - z i) ∈ S := by
    by_cases h : -(R : ℤ) ≤ z i
    · exact .inl (Finset.mem_filter.mpr ⟨hz, h⟩)
    right
    by_cases he : z i = -(R : ℤ) - 1
    · exact .inl he
    have := (mem_rect.mp hz).1 i
    exact .inr (hsub (update_rect hz (by omega)))
  have hhi (z : Site) (hz : z ∈ S) :
      z ∈ rect R (insert i A) ∨ z i = (R : ℤ) + 1 ∨
        Function.update z i (2 * ((R : ℤ) + 1) - z i) ∈ rect R (insert i A) := by
    obtain ⟨hz, hl⟩ := Finset.mem_filter.mp hz
    obtain ⟨h, h'⟩ := mem_rect.mp hz
    by_cases hu : z i ≤ (R : ℤ)
    · left
      apply mem_rect.mpr
      refine ⟨h, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · omega
      · exact h' _ hj
    right
    by_cases he : z i = (R : ℤ) + 1
    · exact .inl he
    have := h i
    exact .inr (update_rect hz (by omega))
  obtain ⟨u, hu, h₁⟩ := cut ν i _ (.inl hlow) hlo (hsub hxs) (hsub hys)
  obtain ⟨v, hv, h₂⟩ := cut ν i _ (.inr hhigh) hhi hxs hys
  have hxi := coord_le x i
  have hyi := coord_le y i
  have hbu := hB u (le_trans (by omega) (coord_le u i))
  have hbv := hB v (le_trans (by omega) (coord_le v i))
  linarith only [h₁, h₂, hbu, hbv]

/-- The cost of doubling a box is at most six exterior correlations. -/
theorem double_bound (ν : CriticalState) (R : ℕ)
    (hx : 2 * latticeRadius x ≤ R) (hy : 2 * latticeRadius y ≤ R)
    {B : ℝ} (hB : ∀ u : Site, R ≤ latticeRadius u → spinCorrelation ν u ≤ B) :
    G (box (2 * R)) x y ≤ G (box R) x y + 6 * B := by
  have h (A : Finset (Fin 3)) :
      G (box (2 * R)) x y ≤ G (rect R A) x y + (A.card : ℝ) * (2 * B) := by
    induction A using Finset.induction_on with
    | empty => simp [rect]
    | @insert i A hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [ih, cut_coordinate ν R A i hx hy hB]
  have he : rect R Finset.univ = box R := by
    ext z
    rw [mem_rect, mem_box_iff_latticeRadius_le]
    simp only [latticeRadius, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
    exact ⟨fun hz => hz.2, fun hz => ⟨fun j => by have := hz j; omega, hz⟩⟩
  have h' := h Finset.univ
  rw [he, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h'
  linarith only [h']

/-- At each doubling the error budget halves. The resulting bound at
arbitrarily large finite radii passes to the full lattice by monotonicity. -/
theorem loss_bound (ν : CriticalState) (hR : 0 < R)
    (hx : 2 * latticeRadius x ≤ R) (hy : 2 * latticeRadius y ≤ R)
    {A : ℝ} (hA : 0 ≤ A)
    (houter : ∀ u : Site, R ≤ latticeRadius u →
      (latticeRadius u : ℝ) * spinCorrelation ν u ≤ A) :
    spinCorrelation ν (y - x) ≤ G (box R) x y + 12 * A / R := by
  have hstep (t : ℕ) (ht : R ≤ t) :
      G (box (2 * t)) x y + 12 * A / ((2 * t : ℕ) : ℝ) ≤ G (box t) x y + 12 * A / t := by
    have hp : 0 < (t : ℝ) := Nat.cast_pos.mpr (hR.trans_le ht)
    have hB (u : Site) (hu : t ≤ latticeRadius u) : spinCorrelation ν u ≤ A / (t : ℝ) := by
      rw [le_div_iff₀' hp]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (ν.spinCorrelation_nonneg u)).trans
        (houter u (ht.trans hu))
    have hd := double_bound ν t (hx.trans ht) (hy.trans ht) hB
    push_cast
    apply (add_le_add_left hd _).trans_eq
    ring
  have hiter (n : ℕ) : ∃ t : ℕ, n ≤ t ∧ R ≤ t ∧
      G (box t) x y + 12 * A / t ≤ G (box R) x y + 12 * A / R := by
    induction n with
    | zero => exact ⟨R, Nat.zero_le _, le_rfl, le_rfl⟩
    | succ n ih =>
      obtain ⟨t, hnt, ht, he⟩ := ih
      exact ⟨2 * t, by omega, by omega, (hstep t ht).trans he⟩
  apply le_of_tendsto (tendsto_G_box ν x y)
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨t, hnt, _, ht⟩ := hiter n
  have hsub : box n ⊆ box t := fun z hz => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hz).trans hnt)
  exact (G_mono hsub x y).trans ((le_add_of_nonneg_right (by positivity)).trans ht)

end IsingI.Interior
end
