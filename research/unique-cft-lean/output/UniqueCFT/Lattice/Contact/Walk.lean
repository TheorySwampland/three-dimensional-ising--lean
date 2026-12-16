module

public import IsingI.Harnack.Cut

/-! Motion between two sites in a single parity class. Every intermediate
point and every coordinate midpoint stays inside the original cube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack

/-- Membership of the same translate of the doubled lattice. -/
def SameParity (x y : Site) : Prop := ∀ i, x i % 2 = y i % 2

private def length₁ (x y : Site) : ℕ := ∑ i, (x i - y i).natAbs

private theorem length₁_le (x y : Site) : length₁ x y ≤ 3 * latticeRadius (x - y) := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => coord_bound (x - y) i)).trans ?_
  simp

variable {o x y : Site} {r : ℕ} {f : Site → ℝ} {b : ℝ}

private theorem advance (hx : latticeRadius (x - o) ≤ r)
    (hy : latticeRadius (y - o) ≤ r) (hp : SameParity x y) (hne : x ≠ y) :
    ∃ z w : Site, ∃ i : Fin 3,
      latticeRadius (z - o) ≤ r ∧ latticeRadius (w - o) ≤ r ∧
      SameParity z y ∧ length₁ z y + 2 ≤ length₁ x y ∧
      ((x = w - Pi.single i 1 ∧ z = w + Pi.single i 1) ∨
       (x = w + Pi.single i 1 ∧ z = w - Pi.single i 1)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let d : ℤ := if x i < y i then 1 else -1
  let w := x + Pi.single i d
  let z := w + Pi.single i d
  have hs : d = 1 ∧ x i + 2 ≤ y i ∨ d = -1 ∧ y i + 2 ≤ x i := by
    have h := hp i
    unfold d
    split <;> omega
  have hc (j : Fin 3) : (z j - o j).natAbs ≤ r ∧ (w j - o j).natAbs ≤ r := by
    have h₁ := (coord_bound (x - o) j).trans hx
    have h₂ := (coord_bound (y - o) j).trans hy
    simp only [Pi.sub_apply] at h₁ h₂
    by_cases hj : j = i
    · subst j
      simp only [z, w, Pi.add_apply, Pi.single_eq_same]
      omega
    · simp [z, w, Pi.single_eq_of_ne hj, h₁]
  refine ⟨z, w, i, Finset.sup_le fun j _ => (hc j).1, Finset.sup_le fun j _ => (hc j).2,
    ?_, ?_, ?_⟩
  · intro j
    have hj := hp j
    simp only [z, w, Pi.add_apply]
    omega
  · unfold length₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j =>
      (x j - y j).natAbs) (Finset.mem_univ i)]
    have hs' : ∑ j ∈ Finset.univ.erase i, (z j - y j).natAbs =
        ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [z, w, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    rw [hs']
    have hi' : (z i - y i).natAbs + 2 ≤ (x i - y i).natAbs := by
      simp only [z, w, Pi.add_apply, Pi.single_eq_same]
      omega
    omega
  · rcases hs with ⟨hd, _⟩ | ⟨hd, _⟩
    · left
      simp [z, w, hd]
    · right
      simp [z, w, hd, Pi.single_neg, sub_eq_add_neg]

/-- Uniform centered two-step differences yield Lipschitz control on
each coordinate parity class in the same closed lattice cube. -/
theorem walk_bound (hb : 0 ≤ b)
    (h : ∀ w, latticeRadius (w - o) ≤ r → ∀ i : Fin 3,
      |f (w + Pi.single i 1) - f (w - Pi.single i 1)| ≤ b)
    (hx : latticeRadius (x - o) ≤ r) (hy : latticeRadius (y - o) ≤ r)
    (hp : SameParity x y) :
    2 * |f x - f y| ≤ 3 * (latticeRadius (x - y) : ℝ) * b := by
  suffices hu : 2 * |f x - f y| ≤ (length₁ x y : ℝ) * b from
    hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast length₁_le x y) hb)
  generalize he : length₁ x y = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hxy : x = y
    · rw [hxy, sub_self, abs_zero, mul_zero]
      positivity
    obtain ⟨z, w, i, hz, hw, hp', hlt, hstep⟩ := advance hx hy hp hxy
    have hdiff : |f x - f z| ≤ b := by
      rcases hstep with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂, abs_sub_comm]
        exact h w hw i
      · rw [h₁, h₂]
        exact h w hw i
    have ht : length₁ z y < n := by omega
    have hl := ih _ ht hz hp' rfl
    have hn : (length₁ z y : ℝ) + 2 ≤ n := by exact_mod_cast (hlt.trans_eq he)
    linarith only [abs_sub_le (f x) (f z) (f y), hl, hdiff,
      mul_le_mul_of_nonneg_right hn hb]

end UniqueCFT.Contact
end
