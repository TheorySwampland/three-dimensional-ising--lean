module

public import UniqueCFT.Lattice.Fusion.GhostGauge
public import UniqueCFT.Lattice.Fusion.GhostResponse

/-!
# Two-probe correlation bounds on deleted domains

All constants are one. The two-probe bound on a surviving set D uses
only the original graph restricted to D. The estimates on ordinary
vertices control both orientations of the two probes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent
open Mixing.Ghost IsingI.Shell

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)

theorem ghost_bound (D : Finset V) :
    (ghost g h k hh hk).corr (lifted D) (.inr false) (.inr true) ≤
      ∑ i ∈ D, ∑ j ∈ D, h i * k j * g.corr D i j := by
  rw [lifted, gauge_corr]
  simp only [relative, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, one_mul]
  have ht := Sign.mean_none_le (array g D) (masked D Finset.univ false h)
    (masked D Finset.univ true k) (array_nonneg g D)
    (masked_nonneg _ _ _ hh) (masked_nonneg _ _ _ hk)
  unfold row at ht
  simp only [array_corr, masked, Finset.mem_univ, and_true, ite_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter] at ht
  simpa only [DSS.mean, Finset.mul_sum, mul_assoc] using ht

theorem ghost_corr_ordinary (D : Finset V) (i j : V) :
    (ghost g h k hh hk).corr (ordinary D) (.inl i) (.inl j) = g.corr D i j := by
  have hz (b : Bool) (f : V → ℝ) : masked D ∅ b f = 0 := by
    funext x
    simp [masked]
  rw [ordinary, gauge_corr, hz, hz, (show field (0 : V → ℝ) 0 = 0 from Sign.field_zero)]
  exact (Sign.zero_join_pair (array g D) i j).trans (array_corr g D i j)

theorem ghost_corrIn_ordinary (D : Finset V) (i j : V) :
    (ghost g h k hh hk).corrIn (ordinary D) (.inl i) (.inl j) = g.corrIn D i j := by
  rw [Graph.corrIn, Graph.corrIn, ghost_corr_ordinary]
  simp [ordinary]

theorem ghost_to_inner (x : V) :
    (ghost g h k hh hk).corr Finset.univ (.inl x) (.inr false) =
      DSS.mean (join (array g Finset.univ) k) (field h 0) (some x) := by
  rw [gauge_corr_univ]
  simp only [relative, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, mul_one]
  rfl

theorem ghost_to_outer (x : V) :
    (ghost g h k hh hk).corr Finset.univ (.inl x) (.inr true) =
      DSS.correlation (join (array g Finset.univ) k) (field h 0) (some x) none :=
  gauge_corr_univ g h k hh hk _ _

theorem ghost_between :
    (ghost g h k hh hk).corr Finset.univ (.inr false) (.inr true) =
      DSS.mean (join (array g Finset.univ) k) (field h 0) none := by
  rw [gauge_corr_univ]
  simp only [relative, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, one_mul]
  rfl

theorem ghost_outer_alone (x : V) :
    (ghost g 0 k le_rfl hk).corr Finset.univ (.inl x) (.inr true) =
      DSS.mean (array g Finset.univ) k x := by
  rw [ghost_to_outer, (show field (0 : V → ℝ) 0 = 0 from Sign.field_zero), Sign.cross_zero]

theorem ghost_inner_alone (x : V) :
    (ghost g h 0 hh le_rfl).corr Finset.univ (.inl x) (.inr false) =
      DSS.mean (array g Finset.univ) h x := by
  rw [ghost_to_inner, Sign.mean_cross_swap, (show field (0 : V → ℝ) 0 = 0 from Sign.field_zero), Sign.cross_zero]

def ghostPotential (x : V) := ∑ i, (h i + k i) * g.corr Finset.univ x i

theorem ghostPotential_eq (x : V) :
    ghostPotential g h k x = row (array g Finset.univ) (h+k) x := by
  simp only [ghostPotential, row, array_corr, Pi.add_apply]

theorem ghost_leg (x : V) (b : Bool) :
    (ghost g h k hh hk).corr Finset.univ (.inl x) (.inr b) ≤ ghostPotential g h k x := by
  rw [ghostPotential_eq]
  cases b
  · rw [ghost_to_inner]
    exact Sign.mean_some_le _ _ _ (array_nonneg _ _) hh hk _
  · rw [ghost_to_outer]
    exact Sign.cross_le _ _ _ (array_nonneg _ _) hh hk _

theorem ghost_pair (x y : V) :
    (ghost g h k hh hk).corr Finset.univ (.inl x) (.inl y) ≤
      g.corr Finset.univ x y + ghostPotential g h k x * ghostPotential g h k y := by
  rw [gauge_corr_univ, ghostPotential_eq, ghostPotential_eq, ← array_corr g Finset.univ x y]
  exact Sign.pair_le _ _ _ (array_nonneg _ _) hh hk x y

theorem ghost_outer_le (x : V) :
    (ghost g h k hh hk).corr Finset.univ (.inl x) (.inr true) ≤
      (ghost g 0 k le_rfl hk).corr Finset.univ (.inl x) (.inr true) +
      ghostPotential g h k x * (ghost g h k hh hk).corr Finset.univ (.inr false) (.inr true) := by
  rw [ghost_to_outer, ghost_outer_alone, ghostPotential_eq, ghost_between]
  exact Sign.cross_le_removed _ _ _ (array_nonneg _ _) hh hk x

theorem ghost_inner_le (x : V) :
    (ghost g h k hh hk).corr Finset.univ (.inl x) (.inr false) ≤
      (ghost g h 0 hh le_rfl).corr Finset.univ (.inl x) (.inr false) +
      ghostPotential g h k x * (ghost g h k hh hk).corr Finset.univ (.inr false) (.inr true) := by
  rw [ghost_to_inner, ghost_inner_alone, ghostPotential_eq, ghost_between,
    Sign.mean_cross_swap, Sign.mean_none_swap, add_comm h k]
  exact Sign.cross_le_removed _ _ _ (array_nonneg _ _) hk hh x

private theorem single_mask (f : V → ℝ) (a b : Bool) :
    masked Finset.univ {b} a f = if a = b then f else 0 := by
  funext i
  by_cases ha : a = b <;> simp [masked, ha]

theorem ghost_outer_mono (x : V) :
    (ghost g 0 k le_rfl hk).corr Finset.univ (.inl x) (.inr true) ≤
      (ghost g h k hh hk).corr Finset.univ (.inl x) (.inr true) := by
  refine le_trans (le_of_eq ?_) ((ghost g h k hh hk).corr_mono
    (Finset.subset_univ (Finset.univ.disjSum {true})) _ _)
  rw [gauge_corr_univ, gauge_corr]
  simp only [single_mask, Bool.false_eq_true, ↓reduceIte]

theorem ghost_inner_mono (x : V) :
    (ghost g h 0 hh le_rfl).corr Finset.univ (.inl x) (.inr false) ≤
      (ghost g h k hh hk).corr Finset.univ (.inl x) (.inr false) := by
  refine le_trans (le_of_eq ?_) ((ghost g h k hh hk).corr_mono
    (Finset.subset_univ (Finset.univ.disjSum {false})) _ _)
  rw [gauge_corr_univ, gauge_corr]
  simp [single_mask]

end UniqueCFT.Fusion
end
