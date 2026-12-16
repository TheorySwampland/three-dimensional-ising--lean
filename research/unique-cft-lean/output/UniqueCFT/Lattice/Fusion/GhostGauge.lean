module

public import UniqueCFT.Lattice.Fusion.GhostField
public import UniqueCFT.Lattice.Fusion.GhostArray
import Mathlib.Tactic.Ring

/-!
# Fixing the sign of the first ghost

Simultaneous reversal leaves every two-point function unchanged. Use
the first ghost as orientation and keep the second as a free sign in a
magnetic field. The vertex domain and the two ghost spins can be deleted
independently.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent FiniteSpin
open Mixing.Ghost

variable {V E : Type}

def orient (a b : Bool) := if a then b else !b

theorem orient_twice (a b : Bool) : orient a (orient a b) = b := by cases a <;> simp [orient]

def gauge : (Bool × (Option V → Bool)) ≃ (V ⊕ Bool → Bool) where
  toFun z := Sum.elim (fun i => orient z.1 (z.2 (some i)))
    (fun b => if b then orient z.1 (z.2 none) else z.1)
  invFun σ := (σ (.inr false), fun x => orient (σ (.inr false))
    (Option.elim x (σ (.inr true)) (fun i => σ (.inl i))))
  left_inv z := by
    refine Prod.ext rfl ?_
    funext i
    cases i <;> exact orient_twice _ _
  right_inv σ := by
    funext z
    rcases z with i|(_|_)
    · exact orient_twice _ _
    · rfl
    · exact orient_twice _ _

def relative (σ : Option V → Bool) : V ⊕ Bool → ℝ :=
  Sum.elim (fun i => DSS.sgn (σ (some i))) (fun b => if b then DSS.sgn (σ none) else 1)

theorem gauge_sign (a : Bool) (σ : Option V → Bool) (x : V ⊕ Bool) :
    sign (gauge (a,σ) x) = DSS.sgn a * relative σ x := by
  rcases x with i|(_|_)
  · cases a <;> cases h : σ (some i) <;> norm_num [gauge, orient, sign, relative, DSS.sgn, h]
  · cases a <;> norm_num [gauge, sign, relative, DSS.sgn]
  · cases a <;> cases h : σ none <;> norm_num [gauge, orient, sign, relative, DSS.sgn, h]

theorem gauge_pair (a : Bool) (σ : Option V → Bool) (x y : V ⊕ Bool) :
    sign (gauge (a,σ) x) * sign (gauge (a,σ) y) = relative σ x * relative σ y := by
  rw [gauge_sign, gauge_sign]
  cases a <;> simp [DSS.sgn]

variable [DecidableEq V]

def masked (D : Finset V) (T : Finset Bool) (b : Bool) (h : V → ℝ) (i : V) :=
  if i ∈ D ∧ b ∈ T then h i else 0

theorem masked_nonneg (D : Finset V) (T : Finset Bool) (b : Bool) {h : V → ℝ}
    (hh : 0 ≤ h) : 0 ≤ masked D T b h := fun i => ite_nonneg (hh i) le_rfl

theorem masked_univ [Fintype V] (b : Bool) (h : V → ℝ) :
    masked Finset.univ Finset.univ b h = h := by
  funext i
  simp [masked]

variable [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)

private theorem sum_labels (T : Finset Bool) (f : Bool → ℝ) :
    ∑ b ∈ T, f b = (if true ∈ T then f true else 0) + if false ∈ T then f false else 0 := by
  have he : (∑ b ∈ T, f b) = ∑ b : Bool, if b ∈ T then f b else 0 := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
  rw [he, Fintype.sum_bool]


private theorem gauge_extra (D : Finset V) (T : Finset Bool) (σ : Option V → Bool) :
    (∑ i ∈ D, ∑ b ∈ T, (if b then k i else h i) *
      (DSS.sgn (σ (some i)) * (if b then DSS.sgn (σ none) else 1))) =
      ∑ i, (masked D T false h i * DSS.sgn (σ (some i)) +
        masked D T true k i * DSS.sgn (σ (some i)) * DSS.sgn (σ none)) := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (by
    intro i _ hi
    simp [masked, hi])]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_labels]
  by_cases ht : true ∈ T <;> by_cases hf : false ∈ T <;>
    simp [masked, hi, ht, hf, mul_assoc, add_comm]

omit [DecidableEq E] in
theorem gauge_mass (D : Finset V) (T : Finset Bool) (a : Bool) (σ : Option V → Bool) :
    let G := ghost g h k hh hk
    boltzmann (G.edges (D.disjSum T)) (edgeExponents G.left G.right) G.coupling (gauge (a,σ)) =
      DSS.mass (join (array g D) (masked D T true k)) (field (masked D T false h) 0) σ := by
  dsimp only
  rw [boltzmann, DSS.mass, Sign.energy_join, array_energy, ghost_edges, Finset.sum_disjSum,
    Finset.sum_product, ← gauge_extra]
  simp only [edgeExponents, monomial_add, RandomCurrent.monomial_single, gauge_pair,
    ghost, relative, Sum.elim_inl, Sum.elim_inr]
  simp only [mul_assoc]

theorem gauge_corr (D : Finset V) (T : Finset Bool) (x y : V ⊕ Bool) :
    (ghost g h k hh hk).corr (D.disjSum T) x y =
      DSS.average (join (array g D) (masked D T true k)) (field (masked D T false h) 0)
        (fun σ => relative σ x * relative σ y) := by
  let : DecidableEq (Option V) := fun a b => Classical.propDecidable (a = b)
  rw [Graph.corr_eq_expectation, expectation, numerator, numerator]
  simp only [monomial_add, RandomCurrent.monomial_single, monomial_zero, mul_one]
  rw [← gauge.sum_comp, ← gauge.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, gauge_mass, gauge_pair]
  rw [← two_mul, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem gauge_corr_univ (x y : V ⊕ Bool) :
    (ghost g h k hh hk).corr Finset.univ x y =
      DSS.average (join (array g Finset.univ) k) (field h 0)
        (fun σ => relative σ x * relative σ y) := by
  have hc := gauge_corr g h k hh hk Finset.univ Finset.univ x y
  rw [masked_univ, masked_univ] at hc
  exact (congrArg (fun D => (ghost g h k hh hk).corr D x y) lifted_univ.symm).trans hc

end UniqueCFT.Fusion
end
