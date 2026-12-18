module

public import StressTensor.Affine.Edge.Band
import Mathlib.Data.Int.Interval

/-! Count all sites that could see a coarse boundary in their low cell.
Each strip costs its width times a two-dimensional area. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D

variable {D : Finset Site} {a : Site} {l n w : ℕ} {M s ρ : ℝ}

theorem card_stripe (h : Region D a l) (n : ℕ) (o : Site) (w : ℕ) (d : Fin 3) :
    (stripe D a l n o w d).card ≤ (l/n + 3)*(4*w + 1)*l^2 := by
  let I (j : Fin 3) := Finset.Ico (a j) (a j + l)
  let J (j : Fin 3) := if j = d then band a l n o w d else I j
  have hj : (stripe D a l n o w d).card ≤ (Fintype.piFinset J).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro i hi
    refine Fintype.mem_piFinset.mpr fun j => ?_
    by_cases he : j = d
    · subst j
      rw [show J d = band a l n o w d by simp [J]]
      exact (Finset.mem_filter.mp hi).2
    rw [show J j = I j by simp [J, he]]
    exact Finset.mem_Ico.mpr ((h _).mp i.property j)
  have hc (j : Fin 3) : (I j).card = l := by unfold I; rw [Int.card_Ico]; omega
  have hp : (Fintype.piFinset J).card = (band a l n o w d).card * l^2 := by
    rw [Fintype.card_piFinset, Fin.prod_univ_three]
    fin_cases d <;> simp [J, hc] <;> ring
  rw [hp] at hj
  exact hj.trans (Nat.mul_le_mul_right _ (card_band a l n o w d))

theorem card_bad (h : Region D a l) (n : ℕ) (o : Site) (w : ℕ) :
    (bad D a l n o w).card ≤ 3*((l/n + 3)*(4*w + 1)*l^2) := by
  exact (Finset.card_biUnion_le_card_mul _ _ _ (fun d _ => card_stripe h n o w d)).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin])

theorem card_bad_real (h : Region D a l) (hs : 0 < s) (hn : s ≤ 3*n)
    (hM : 1 ≤ M) (hl : (l:ℝ) ≤ M*s) (hw : 0 < w) (hw' : (w:ℝ) ≤ ρ*s) (o : Site) :
    ((bad D a l n o w).card:ℝ) ≤ 90 * ρ * M^3 * s^3 := by
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hq : ((l/n:ℕ):ℝ)*n ≤ l := by exact_mod_cast Nat.div_mul_le_self l n
  have h₁ : ((l/n:ℕ):ℝ) + 3 ≤ 6*M := by
    have hq' : ((l/n:ℕ):ℝ) ≤ 3*M := by
      apply le_of_mul_le_mul_right _ hs
      calc
        _ ≤ ((l/n:ℕ):ℝ)*(3*n) := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 3*(((l/n:ℕ):ℝ)*n) := by ring
        _ ≤ 3*(M*s) := mul_le_mul_of_nonneg_left (hq.trans hl) (by norm_num)
        _ = _ := by ring
    linarith
  have h₂ : 4*(w:ℝ)+1 ≤ 5*(ρ*s) := by linarith
  have hm := zero_lt_one.trans_le hM
  have hρ := (zero_lt_one.trans_le hw₁).trans_le hw'
  calc
    _ ≤ 3*((((l/n:ℕ):ℝ)+3)*(4*(w:ℝ)+1)*(l:ℝ)^2) := by exact_mod_cast card_bad h n o w
    _ ≤ 3*((6*M)*(5*(ρ*s))*(M*s)^2) := by gcongr
    _ = _ := by ring

end StressTensor.Affine.Edge
end
