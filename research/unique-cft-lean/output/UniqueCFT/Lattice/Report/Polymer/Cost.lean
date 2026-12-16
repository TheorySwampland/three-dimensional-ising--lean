module

public import UniqueCFT.Lattice.Report.Polymer.CostScale
public import UniqueCFT.Lattice.Report.Polymer.ContactCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For any fine polymer weight above one, every sufficiently large
block ratio admits a common bound on all the translated gates that
touch a given coarse neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical

theorem gate_cost {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ C : ℝ, 0 < C ∧
      ∀ (A : Type) (b : Piece A) (I : Finset Site) (i : Site),
        (∑ k ∈ I, if ¬ Disjoint (footprint n b.sites k) (around i 3)
          then κ^(length n b.length) * b.size else 0) ≤ C * b.cost r := by
  have hk : 1 ≤ κ := one_le_mul_of_one_le_of_one_le radius_gt.le (one_le_pow₀ budget_gt.le)
  obtain ⟨B,hB,hb⟩ := weighted_length hr hk
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (eventually_gt_atTop 0))
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨he,hp⟩ := hN n hn
  refine ⟨729*(343*(n:ℝ)^3)*B,by positivity,?_⟩
  intro A b I i
  have hm : ((I.filter fun k => ¬ Disjoint (footprint n b.sites k) (around i 3)).card : ℝ) ≤
      729*(b.length:ℝ)*(343*(n:ℝ)^3) := by
    exact_mod_cast contact_count hp b I i
  have hz := b.nonneg
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hm
    (mul_nonneg (pow_nonneg κ_pos.le _) hz)).trans ?_
  have hh : (b.length:ℝ)*κ^(length n b.length) ≤ B*r^b.length := he b.length
  rw [Piece.cost]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 729*(343*(n:ℝ)^3))) hz).trans_eq (by ring))

end UniqueCFT.Report.Polymer
end
