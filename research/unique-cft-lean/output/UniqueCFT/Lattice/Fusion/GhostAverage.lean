module

public import UniqueCFT.Lattice.Fusion.GhostBound
public import UniqueCFT.Lattice.Fusion.GhostMoment

/-!
# Reading the probes in the original zero-field law

Both probe spins may be summed explicitly. The remaining observables
are hyperbolic functions of the original linear statistics, with no
change of graph or normalization of the ordinary coupling.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent
open IsingI.Harnack

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)

omit [DecidableEq E] in
theorem array_univ : array g Finset.univ = coupling g := by
  funext i j
  let f (e : E) := if j = g.right e then (if i = g.left e then g.coupling e else 0) else 0
  have he : g.edges Finset.univ = Finset.univ := by ext; simp
  exact (Finset.sum_coe_sort (g.edges Finset.univ) f).trans
    (congrArg (fun D : Finset E => ∑ e ∈ D, f e) he)

theorem ghost_bias :
    (ghost g h k hh hk).corr Finset.univ (.inr false) (.inr true) =
      (DSS.part (coupling g) (h+k) - DSS.part (coupling g) (h-k)) /
      (DSS.part (coupling g) (h+k) + DSS.part (coupling g) (h-k)) := by
  rw [ghost_between, array_univ, Sign.mean_none]

theorem ghost_average :
    (ghost g h k hh hk).corr Finset.univ (.inr false) (.inr true) =
      DSS.average (coupling g) 0 (fun σ =>
        Real.sinh (∑ i, h i * DSS.sgn (σ i)) * Real.sinh (∑ i, k i * DSS.sgn (σ i))) /
      DSS.average (coupling g) 0 (fun σ =>
        Real.cosh (∑ i, h i * DSS.sgn (σ i)) * Real.cosh (∑ i, k i * DSS.sgn (σ i))) :=
  (ghost_bias g h k hh hk).trans (Sign.average_interaction (coupling g) h k)

theorem ghost_average_inner (x : V) :
    (ghost g h 0 hh le_rfl).corr Finset.univ (.inl x) (.inr false) =
      DSS.average (coupling g) 0 (fun σ => DSS.sgn (σ x) *
        Real.sinh (∑ i, h i * DSS.sgn (σ i))) /
      DSS.average (coupling g) 0 (fun σ => Real.cosh (∑ i, h i * DSS.sgn (σ i))) := by
  rw [ghost_inner_alone, array_univ]
  exact Sign.average_magnetization _ _ _

theorem ghost_average_outer (x : V) :
    (ghost g 0 k le_rfl hk).corr Finset.univ (.inl x) (.inr true) =
      DSS.average (coupling g) 0 (fun σ => DSS.sgn (σ x) *
        Real.sinh (∑ i, k i * DSS.sgn (σ i))) /
      DSS.average (coupling g) 0 (fun σ => Real.cosh (∑ i, k i * DSS.sgn (σ i))) := by
  rw [ghost_outer_alone, array_univ]
  exact Sign.average_magnetization _ _ _

end UniqueCFT.Fusion
end
