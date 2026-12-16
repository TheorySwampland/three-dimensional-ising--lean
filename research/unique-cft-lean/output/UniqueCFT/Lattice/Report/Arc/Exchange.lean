module

public import UniqueCFT.Lattice.Report.Arc.Cells
public import UniqueCFT.Lattice.Report.Arc.Connection
import Mathlib.Tactic.Abel

/-! Exact cancellation of the covariance terms against the moved
insertion. The two remaining finite sums are a density difference
and a difference of cutoff weights within each coarse cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null TensorProduct
open scoped TensorProduct

variable {A B H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (L : Local B Y →ₗ[B] Mark B H)

def pairAt (J Z : Local B Y) (z : Site) :=
  L (prod B Y J (shiftA B Y z Z))

variable (R : Module.End B (Local B Y)) (U : Site → Local B Y → Local B Y)
    (V I J : Local B Y) (χ ζ : Site →₀ ℝ) (hn : 0 < n)

theorem balance_read (hu : ∀ z, L (U z J) = 0) :
    L (balance n R U V I J χ (cellWeight hn ζ)) =
      L (R (prod B Y J (insertions V ζ))) -
        (∑ s ∈ Seam.cell n 0, weigh (cellWeight hn ζ s)
          (pairAt L (R J) (R (shiftA B Y s V)))) - weigh χ (pairAt L (R J) I) := by
  have he : L (R (prod B Y J (insertions V ζ))) =
      ∑ s ∈ Seam.cell n 0, weigh (cellWeight hn ζ s)
        (fun z => L (R (prod B Y J (shiftA B Y (n • z+s) V)))) := by
    rw [prod_insertions,weigh_linear,weigh_linear,
      weigh_cells hn ζ (fun u => L (R (prod B Y J (shiftA B Y u V))))]
  rw [he]
  unfold pairAt
  simp only [balance,map_add,map_sum,weigh_linear,map_sub,weigh_sub,hu,weigh_zero,
    Finset.sum_sub_distrib]
  abel

theorem transport_read (n : ℕ) :
    weigh χ (pairAt L J (V-transported n R V I)) =
      weigh χ (pairAt L J V) -
        ((∑ s ∈ Seam.cell n 0, weigh χ (pairAt L J (R (shiftA B Y s V)))) +
          weigh χ (pairAt L J I)) := by
  unfold pairAt
  simp only [transported,map_add,map_sub,map_sum,weigh_sub,weigh_add,weigh_sum]

def edgeTerms (J : Local B Y) :=
  weigh χ (pairAt L (R J) (V-transported n R V I)) +
    ∑ s ∈ Seam.cell n 0,
      (weigh χ (pairAt L (R J) (R (shiftA B Y s V))) -
        weigh (cellWeight hn ζ s) (pairAt L (R J) (R (shiftA B Y s V))))

theorem edge_eq (hu : ∀ z, L (U z J) = 0) :
    L (balance n R U V I J χ (cellWeight hn ζ)) +
      L (prod B Y (R J) (insertions V χ)) -
      L (R (prod B Y J (insertions V ζ))) =
      edgeTerms L R V I χ ζ hn J := by
  rw [balance_read L R U V I J χ ζ hn hu,edgeTerms,transport_read,
    Finset.sum_sub_distrib,prod_insertions (R J) V χ,weigh_linear L]
  unfold pairAt
  abel

variable (D : Differential A B) (R' : Module.End A (Local A Y))
    (M : Mark A H →ₗ[A] Local A Y) (C : Module.End A (Mark A H))

theorem exchange_identity (hR : D.lowerMap R' = R) (hl : ∀ J, L (R J) = D.lowerMap C (L J))
    (hu : ∀ z J, L (U z J) = 0) (v : Mark B H) :
    let J := D.lowerMap M v
    (connection D L (R'.comp M) V χ - D.lowerMap C * connection D L M V ζ) v =
    L (D.dotMap R' J - balance n R U V I J χ (cellWeight hn ζ)) +
      edgeTerms L R V I χ ζ hn J := by
  dsimp only
  rw [← edge_eq L R U V I _ χ ζ hn (fun z => hu z _)]
  simp only [connection,LinearMap.sub_apply,LinearMap.comp_apply,mul_apply_eq_comp,
    covariant_apply,D.dot_comp,D.lower_comp,hR,LinearMap.add_apply,map_sub,map_add,hl]
  abel

end UniqueCFT.Report.Arc
end
