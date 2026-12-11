module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane sums and absorption in the sliding infrared estimate

A square shell of radius `s` has exactly `8s` sites. Beyond a sufficiently
large multiple of the base scale the inverse-cube estimate therefore costs
only a small fraction of the tail supremum. This fraction can be absorbed
even after passing from a difference of axis correlations to a point value.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding

private def square (r : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r

private theorem mem_square {r : ℕ} {z : ℤ × ℤ} :
    z ∈ square r ↔ max z.1.natAbs z.2.natAbs ≤ r := by
  rw [square, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

private theorem square_succ (r : ℕ) : square r ⊆ square (r + 1) :=
  fun _ hz => mem_square.mpr ((mem_square.mp hz).trans r.le_succ)

private theorem card_square (r : ℕ) : (square r).card = (2*r + 1)^2 := by
  have hi : (Finset.Icc (-(r : ℤ)) r).card = 2*r + 1 := by rw [Int.card_Icc]; omega
  rw [square, Finset.card_product, hi, sq]

private theorem card_shell (r : ℕ) : (square (r+1) \ square r).card = 8*(r+1) := by
  have h := Finset.card_sdiff_add_card_eq_card (square_succ r)
  rw [card_square, card_square] at h
  nlinarith only [h]

/-- The sum on a shell is bounded by a telescoping difference of reciprocal radii. -/
private theorem shell_bound {r : ℕ} (hr : 0 < r) {A : ℝ} (hA : 0 ≤ A)
    (g : ℤ × ℤ → ℝ) (hg : ∀ z ∈ square (r+1) \ square r, g z ≤ A / ((r : ℝ) + 1)^3) :
    (∑ z ∈ square (r+1) \ square r, g z) + 8*A/((r : ℝ)+1) ≤ 8*A/r := by
  have h := Finset.sum_le_card_nsmul _ _ _ hg
  rw [nsmul_eq_mul, card_shell] at h
  push_cast at h
  refine (add_le_add_left h _).trans ?_
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  field_simp
  linarith only [hA]

/-- Sum a uniform bound in a square and an inverse cube outside it. No sign
condition is imposed on the summands or shape condition on the finite set. -/
private theorem plane_estimate {R : ℕ} (hR : 0 < R) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (f : ℤ × ℤ → ℝ) (hnear : ∀ z, f z ≤ H)
    (hfar : ∀ (z : ℤ × ℤ) (s : ℕ), s = max z.1.natAbs z.2.natAbs → R < s →
      f z ≤ A / (s : ℝ)^3) (S : Finset (ℤ × ℤ)) :
    (∑ z ∈ S, f z) ≤ (2*(R : ℝ) + 1)^2 * H + 8*A/R := by
  let g (z : ℤ × ℤ) := max (f z) 0
  have hbox (n : ℕ) : (∑ z ∈ square (R+n), g z) + 8*A/((R+n : ℕ) : ℝ) ≤
      (2*(R : ℝ) + 1)^2 * H + 8*A/R := by
    induction n with
    | zero =>
      have hb := Finset.sum_le_card_nsmul (square R) g H fun z _ => max_le (hnear z) hH
      rw [nsmul_eq_mul, card_square] at hb
      push_cast at hb
      exact add_le_add_left hb _
    | succ n ih =>
      have h := shell_bound (r := R+n) (by omega) hA g (by
        intro z hz
        rw [Finset.mem_sdiff, mem_square, mem_square] at hz
        have hb := hfar z (R+n+1) (by omega) (by omega)
        rw [Nat.cast_add, Nat.cast_one] at hb
        exact max_le hb (by positivity))
      rw [Nat.add_succ, ← Finset.sum_sdiff (square_succ (R+n)), Nat.cast_add _ 1, Nat.cast_one]
      linarith only [ih, h]
  let n := S.sup fun z => max z.1.natAbs z.2.natAbs
  have hsub : S ⊆ square (R+n) := fun _ hz =>
    mem_square.mpr ((Finset.le_sup hz).trans (Nat.le_add_left n R))
  calc
    _ ≤ ∑ z ∈ S, g z := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ z ∈ square (R+n), g z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
    _ ≤ _ := (le_add_of_nonneg_right (by positivity)).trans (hbox n)

/-- Take a square whose radius is a large fixed multiple of `k` to reduce
the contribution of the exterior to at most `M / 128`. -/
theorem plane_sum (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 0 < k → ∀ B M : ℝ, 0 ≤ B → 0 ≤ M →
      ∀ f : ℤ × ℤ → ℝ, (∀ z, f z ≤ C * B / (k : ℝ)^2) →
      (∀ (z : ℤ × ℤ) (s : ℕ), s = max z.1.natAbs z.2.natAbs → 64*k ≤ s →
        f z ≤ C * k * M / (s : ℝ)^3) →
      ∀ S : Finset (ℤ × ℤ), (∑ z ∈ S, f z) ≤ D * B + M / 128 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (64 + 1024*C)
  have hL64 : 64 ≤ L := by exact_mod_cast (show 64 ≤ (L : ℝ) by linarith)
  have hLpos : 0 < L := by omega
  refine ⟨(3 * (L : ℝ))^2 * C, by positivity, ?_⟩
  intro k hk B M hB hM f hnear hfar S
  have hR : 0 < L*k := by positivity
  have hR64 := Nat.mul_le_mul_right k hL64
  refine (plane_estimate hR (A := C * k * M) (by positivity) (by positivity) f hnear
    (fun z s hs h => hfar z s hs (hR64.trans h.le)) S).trans (add_le_add ?_ ?_)
  · have hR1 : 1 ≤ ((L*k : ℕ) : ℝ) := by exact_mod_cast hR
    calc
      _ ≤ (3 * ((L*k : ℕ) : ℝ))^2 * (C * B / (k : ℝ)^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      _ = _ := by rw [Nat.cast_mul]; field_simp
  · rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right (show 1024*C ≤ (L : ℝ) by linarith)
      (show 0 ≤ (k : ℝ)*M by positivity)]

/-- Absorb the tail supremum after comparing each large `n` with `4 * (n / 4)`.
The residual correlation at twice this scale costs at most five eighths
of the same supremum. -/
theorem absorb (D : ℝ) (hD : 0 < D) :
    ∃ E : ℝ, 0 < E ∧ ∀ q : ℕ → ℝ, Antitone q → (∀ n, 0 ≤ q n) →
      (∃ A : ℝ, ∀ n : ℕ, 0 < n → (n : ℝ) * q n ≤ A) →
      ∀ k : ℕ, 0 < k →
      (∀ M : ℝ, 0 ≤ M → (∀ n : ℕ, k ≤ n → (n : ℝ) * q n ≤ M) →
        ∀ t : ℕ, 4*k ≤ t →
          (t : ℝ) * (q (4*t) - q (8*t)) ≤ 4 * (D * ((k : ℝ) * q k) + M / 128)) →
      ∀ n : ℕ, k ≤ n → (n : ℝ) * q n ≤ E * ((k : ℝ) * q k) := by
  refine ⟨8 * (16 + 20*D), by positivity, ?_⟩
  rintro q hq hpos ⟨A, hA⟩ k hk hdiff n hn
  let T := (fun j : ℕ => (j : ℝ) * q j) '' Set.Ici k
  let M := sSup T
  have hbdd : BddAbove T := by
    refine ⟨A, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact hA j (hk.trans_le hj)
  have htail (j : ℕ) (hj : k ≤ j) : (j : ℝ) * q j ≤ M := le_csSup hbdd ⟨j, hj, rfl⟩
  have hB := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hpos k)
  have hM := hB.trans (htail k le_rfl)
  have hsup : M ≤ (16 + 20*D) * ((k : ℝ) * q k) + 7/8 * M := by
    refine csSup_le ⟨_, k, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    change k ≤ j at hj
    change (j : ℝ) * q j ≤ _
    by_cases hsmall : j ≤ 16*k
    · have h := mul_le_mul (show (j : ℝ) ≤ 16*k by exact_mod_cast hsmall) (hq hj)
        (hpos j) (by positivity)
      linarith only [h, hM, mul_nonneg hD.le hB]
    · let t := j/4
      have ht : 4*k ≤ t := by unfold t; omega
      have h := mul_le_mul (show (j : ℝ) ≤ 5*t by
          exact_mod_cast (show j ≤ 5*t by unfold t; omega))
        (hq (show 4*t ≤ j by unfold t; omega)) (hpos j) (by positivity)
      have h8 := htail (8*t) (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h8
      linarith only [h, hdiff M hM htail t ht, h8, hM, hB]
  exact (htail n hn).trans (by linarith only [hsup])

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
end
