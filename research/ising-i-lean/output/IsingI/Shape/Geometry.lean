module

public import IsingI.Shape.Basic
import IsingI.Geometry
import NonzeroQFT.BalancedSusceptibility

/-! A comparison cube for four labels at two possibly very different
scales. Each coordinate is displaced away from the fourth label. -/

@[expose] public section
noncomputable section
namespace IsingI.Shape

open ConstructiveQFT.Model.Ising3D.ScalingLimit

private theorem coordinate_bound (x y : Site) (j : Fin 3) :
    (x j - y j).natAbs ≤ latticeRadius (x - y) :=
  Finset.le_sup (f := fun i => ((x - y) i).natAbs) (Finset.mem_univ j)

/-- On the comparison cube, the distance from each nearby label is
between r and 6r, and the distance to b is between t and 6t. The sign
choice in each coordinate makes its distance from b additive. -/
private theorem far_cube (a b : Site) {r t : ℕ} (hr : 2 ≤ r) (hrt : r ≤ t)
    (ht : t = max 2 (latticeRadius (b - a))) :
    ∃ S : Finset Site, (r : ℝ)^3 ≤ S.card ∧
      (∀ x ∈ S, ∀ y ∈ S, y - x ∈ box r) ∧
      (∀ x ∈ S, ∀ y : Site, latticeRadius (y - a) ≤ r →
        r ≤ latticeRadius (x - y) ∧ x - y ∈ box (6 * r)) ∧
      (∀ x ∈ S, t ≤ latticeRadius (x - b) ∧ x - b ∈ box (6 * t)) := by
  let p : Site := fun j => if a j ≤ b j then a j - 5 * r else a j + 4 * r
  let S : Finset Site := Fintype.piFinset fun j => Finset.Icc (p j) (p j + r)
  have hx (x : Site) (h : x ∈ S) (j : Fin 3) : p j ≤ x j ∧ x j ≤ p j + r :=
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h j)
  have hdist (x : Site) (h : x ∈ S) (j : Fin 3) :
      4 * r ≤ (x j - a j).natAbs ∧ (x j - a j).natAbs ≤ 5 * r ∧
      (x j - b j).natAbs = (x j - a j).natAbs + (b j - a j).natAbs := by
    have hh := hx x h j
    by_cases hj : a j ≤ b j <;> simp only [p, hj, ite_true, ite_false] at hh <;> omega
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · have hside (j : Fin 3) : (Finset.Icc (p j) (p j + r)).card = r + 1 := by
      rw [Int.card_Icc]
      omega
    have hcard : S.card = (r + 1)^3 := by simp [S, hside]
    rw [hcard, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ _)) _
  · intro x h y h'
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
    have h₁ := hx x h j
    have h₂ := hx y h' j
    rw [Pi.sub_apply]
    omega
  · intro x h y hy
    constructor
    · have h₁ := hdist x h 0
      have h₂ := coordinate_bound y a 0
      exact le_trans (by omega) (coordinate_bound x y 0)
    · refine mem_box_iff_latticeRadius_le.mpr (Finset.sup_le fun j _ => ?_)
      have h₁ := hdist x h j
      have h₂ := coordinate_bound y a j
      rw [Pi.sub_apply]
      omega
  · intro x h
    constructor
    · rw [ht]
      refine max_le ?_ (Finset.sup_le fun j _ => ?_)
      · have h₁ := hdist x h 0
        exact le_trans (by omega) (coordinate_bound x b 0)
      · have h₁ := hdist x h j
        rw [Pi.sub_apply]
        exact le_trans (by omega) (coordinate_bound x b j)
    · refine mem_box_iff_latticeRadius_le.mpr (Finset.sup_le fun j _ => ?_)
      have h₁ := hdist x h j
      have h₂ := coordinate_bound b a j
      rw [Pi.sub_apply]
      omega

/-- One cube controls all four legs at their respective scales, with a
uniform comparison even for coincident labels and unbounded scale ratio. -/
theorem exists_window (ν : CriticalState) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ z, Ordered z →
      ∃ S : Finset Site, (R z : ℝ)^3 ≤ S.card ∧
        (∀ x ∈ S, ∀ y ∈ S, y - x ∈ box (R z)) ∧
        (∀ i, ∀ x ∈ S, l * leg ν z i ≤ spinCorrelation ν (x - z i)) ∧
        (∀ i, ∀ x ∈ S, spinCorrelation ν (x - z i) ≤ u * leg ν z i) := by
  obtain ⟨l, hl, hcomp⟩ := correlation_comparison ν 6 (by decide)
  refine ⟨l, 27, hl, by norm_num, ?_⟩
  intro z hz
  obtain ⟨S, hcard, hdiam, hnear, hfar⟩ :=
    far_cube (z 0) (z 3) (two_le_R z) hz.R_le_T rfl
  have hsmall (i : Fin 4) (hi : i ≠ 3) : latticeRadius (z i - z 0) ≤ R z := by
    fin_cases i
    · simp [latticeRadius]
    · exact hz.1.trans (le_max_right _ _)
    · exact le_max_right _ _
    · exact (hi rfl).elim
  have hall (i : Fin 4) (x : Site) (hx : x ∈ S) :
      l * leg ν z i ≤ spinCorrelation ν (x - z i) ∧
      spinCorrelation ν (x - z i) ≤ 27 * leg ν z i := by
    by_cases hi : i = 3
    · subst i
      rw [leg, ite_eq_left rfl]
      have h := hcomp (T z) (T_pos z) (x - z 3)
      exact ⟨h.1 (hfar x hx).2, h.2 (hfar x hx).1⟩
    · rw [leg, ite_eq_right hi]
      have h := hcomp (R z) (R_pos z) (x - z i)
      have hx' := hnear x hx (z i) (hsmall i hi)
      exact ⟨h.1 hx'.2, h.2 hx'.1⟩
  exact ⟨S, hcard, hdiam, fun i x hx => (hall i x hx).1, fun i x hx => (hall i x hx).2⟩

end IsingI.Shape
end
