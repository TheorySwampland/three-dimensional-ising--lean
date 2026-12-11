module

public import NonGaussianQFT.Annulus.VisitGrid
public import NonGaussianQFT.Grid.Source

/-! Finite-window convergence transfers the marked visit estimates to
the lattice. The finite domains need only contain the specified endpoints,
visited sites and the new deterministic marks eventually. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter

variable (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
include h

theorem sourceLimit_avoid_first_le (W : Finset Site) (x b y : Site) :
    sourceLimit x b (fun K => avoids W K * visits y K) ≤
      spinCorrelation ν (y - x) * sourceLimit y b (avoids W) := by
  refine le_of_tendsto_of_tendsto
    (tendsto_source ν h x b ((LocalObs.avoids W).mul (LocalObs.visits y)))
    ((tendsto_source ν h y b (LocalObs.avoids W)).const_mul _) ?_
  filter_upwards [eventually_ge_atTop ({x, b, y} : Finset Site)] with D hD
  exact source_avoid_first_le ν (hD (by simp)) (hD (by simp)) (hD (by simp)) W

theorem sourceLimit_avoid_second_le (W : Finset Site) (x b y z : Site) :
    sourceLimit x b (fun K => avoids W K * (visits y K * visits z K)) ≤
      spinCorrelation ν (y - x) * spinCorrelation ν (z - y) * sourceLimit z b (avoids W) +
      spinCorrelation ν (z - x) * spinCorrelation ν (y - z) * sourceLimit y b (avoids W) := by
  have ht (a : Site) := tendsto_source ν h a b (LocalObs.avoids W)
  refine le_of_tendsto_of_tendsto
    (tendsto_source ν h x b ((LocalObs.avoids W).mul ((LocalObs.visits y).mul (LocalObs.visits z))))
    (((ht z).const_mul _).add ((ht y).const_mul _)) ?_
  filter_upwards [eventually_ge_atTop ({x, b, y, z} : Finset Site)] with D hD
  exact source_avoid_second_le ν (hD (by simp)) (hD (by simp)) (hD (by simp)) (hD (by simp)) W

/-- An additional deterministic set of marks costs at most the previous
long mass times its two-point charge. -/
theorem sourceLimit_avoid_loss_le (W W' : Finset Site) (x b y : Site) :
    spinCorrelation ν (y - x) * sourceLimit y b (avoids (W ∪ W')) -
      sourceLimit x b (fun K => avoids (W ∪ W') K * visits y K) ≤
    spinCorrelation ν (y - x) * sourceLimit y b (avoids W) -
      sourceLimit x b (fun K => avoids W K * visits y K) +
    sourceLimit y b (avoids W) *
      (∑ w ∈ W', spinCorrelation ν (w - x) * spinCorrelation ν (y - w)) := by
  have ht (U : Finset Site) := tendsto_source ν h y b (LocalObs.avoids U)
  have hl (U : Finset Site) := ((ht U).const_mul (spinCorrelation ν (y - x))).sub
    (tendsto_source ν h x b ((LocalObs.avoids U).mul (LocalObs.visits y)))
  refine le_of_tendsto_of_tendsto (hl (W ∪ W')) ((hl W).add ((ht W).mul_const _)) ?_
  filter_upwards [eventually_ge_atTop ({x, b, y} : Finset Site), eventually_ge_atTop W']
    with D hD hW'
  exact source_avoid_loss_le ν (hD (by simp)) (hD (by simp)) (hD (by simp)) W hW'

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
