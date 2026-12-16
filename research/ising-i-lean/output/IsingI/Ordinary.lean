module

public import IsingI.Correction.Buffer
public import IsingI.Ordinary.Avoid
public import IsingI.Ordinary.Magnetization
public import IsingI.Ordinary.Monotone

/-! Compare an ordinary two-vacuum hit with a uniform bound on the
single-wire magnetization. The containing lattice domain can be enlarged
after the current comparison, even when the initial domain has holes. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent Grid

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Only the part of the target in the induced graph needs to be wired.
Any common upper bound on the finite-field means controls the hit. -/
theorem ordinaryHit_le_mean_sq (g : Graph V E) (D W : Finset V) (w : V) (hw : w ∈ D)
    (M : ℝ) (hm : ∀ t : ℝ, 0 ≤ t →
      DSS.mean (ordinaryCoupling g D) (ordinaryField t (W ∩ D)) w ≤ M) :
    ordinaryHit g D w W ≤ M ^ 2 := by
  rw [ordinaryHit_inter g hw W]
  refine (ordinaryHit_le_ratio_sq g hw Finset.inter_subset_right).trans ?_
  exact pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => g.Z_nonneg _ _)
    (ordinaryDen_pos g D _).le) (ordinaryRatio_le g D _ w M hm) 2

/-- The ordinary two-vacuum cluster can be bounded by the positive box
field in any enclosing lattice domain. -/
theorem ordinaryComparison : OrdinaryComparison WireBound.mag := by
  intro n D w hw o r T hT _ M _ hm
  apply ordinaryHit_le_mean_sq _ _ _ _ hw M
  exact fun t ht => (ordinaryMean_le n D w o r T hT t ht).trans (hm t ht)

end IsingI.BoxHit
end
