module

public import IsingI.Prefix.Survival
public import NonGaussianQFT.Annulus.VisitBasic
public import NonGaussianQFT.Annulus.VisitGrid

/-! First and second visits with a fixed finite set of previous marks.
We use the finite visit estimates of NonGaussianQFT.Annulus.VisitGrid and
adapt the limit and averaging arguments of VisitLimit and Visit to shell decay. -/

@[expose] public section
noncomputable section
open IsingI.Prefix

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter

variable (ν : CriticalState) (h : VanishingShell ν)
include h

theorem sourceLimit_avoid_first_le_of_shell (W : Finset Site) (x b y : Site) :
    sourceLimit x b (fun K => avoids W K * visits y K) ≤
      spinCorrelation ν (y - x) * sourceLimit y b (avoids W) := by
  refine le_of_tendsto_of_tendsto
    (tendsto_source_of_shell ν h x b ((LocalObs.avoids W).mul (LocalObs.visits y)))
    ((tendsto_source_of_shell ν h y b (LocalObs.avoids W)).const_mul _) ?_
  filter_upwards [eventually_ge_atTop ({x, b, y} : Finset Site)] with D hD
  exact source_avoid_first_le ν (hD (by simp)) (hD (by simp)) (hD (by simp)) W

theorem sourceLimit_avoid_second_le_of_shell (W : Finset Site) (x b y z : Site) :
    sourceLimit x b (fun K => avoids W K * (visits y K * visits z K)) ≤
      spinCorrelation ν (y - x) * spinCorrelation ν (z - y) * sourceLimit z b (avoids W) +
      spinCorrelation ν (z - x) * spinCorrelation ν (y - z) * sourceLimit y b (avoids W) := by
  have ht (a : Site) := tendsto_source_of_shell ν h a b (LocalObs.avoids W)
  refine le_of_tendsto_of_tendsto
    (tendsto_source_of_shell ν h x b ((LocalObs.avoids W).mul ((LocalObs.visits y).mul (LocalObs.visits z))))
    (((ht z).const_mul _).add ((ht y).const_mul _)) ?_
  filter_upwards [eventually_ge_atTop ({x, b, y, z} : Finset Site)] with D hD
  exact source_avoid_second_le ν (hD (by simp)) (hD (by simp)) (hD (by simp)) (hD (by simp)) W

/-- An additional deterministic set of marks costs at most the previous
long mass times its two-point charge. -/
theorem sourceLimit_avoid_loss_le_of_shell (W W' : Finset Site) (x b y : Site) :
    spinCorrelation ν (y - x) * sourceLimit y b (avoids (W ∪ W')) -
      sourceLimit x b (fun K => avoids (W ∪ W') K * visits y K) ≤
    spinCorrelation ν (y - x) * sourceLimit y b (avoids W) -
      sourceLimit x b (fun K => avoids W K * visits y K) +
    sourceLimit y b (avoids W) *
      (∑ w ∈ W', spinCorrelation ν (w - x) * spinCorrelation ν (y - w)) := by
  have ht (U : Finset Site) := tendsto_source_of_shell ν h y b (LocalObs.avoids U)
  have hl (U : Finset Site) := ((ht U).const_mul (spinCorrelation ν (y - x))).sub
    (tendsto_source_of_shell ν h x b ((LocalObs.avoids U).mul (LocalObs.visits y)))
  refine le_of_tendsto_of_tendsto (hl (W ∪ W')) ((hl W).add ((ht W).mul_const _)) ?_
  filter_upwards [eventually_ge_atTop ({x, b, y} : Finset Site), eventually_ge_atTop W']
    with D hD hW'
  exact source_avoid_loss_le ν (hD (by simp)) (hD (by simp)) (hD (by simp)) W hW'

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark

open Grid

variable (m : Mark) (ν : CriticalState) (h : VanishingShell ν)
include h

/-- Interchange a finite marking experiment and a local source observable. -/
theorem sourceLimit_keep_mul_of_shell (x b : Site) {F : Obs} (hf : LocalObs F) :
    sourceLimit x b (fun K => m.keep K * F K) =
      m.avg (fun W => sourceLimit x b (fun K => avoids W K * F K)) := by
  induction m with
  | fixed W => rfl
  | mix p hp hp' a c ha hc =>
    have he (K : Finset Site) : (mix p hp hp' a c).keep K * F K =
        p * (a.keep K * F K) + (1 - p) * (c.keep K * F K) := by
      simp only [keep, avg_mix, add_mul, mul_assoc]
    simp only [he, sourceLimit_add_of_shell ν h x b ((a.localObs_keep.mul hf).const_mul p)
      ((c.localObs_keep.mul hf).const_mul (1 - p)),
      sourceLimit_const_mul_of_shell ν h x b p (a.localObs_keep.mul hf),
      sourceLimit_const_mul_of_shell ν h x b (1 - p) (c.localObs_keep.mul hf), ha, hc, avg_mix]

private theorem long_eq_source (x b : Site) :
    m.long x b = m.avg (fun W => sourceLimit x b (avoids W)) := by
  simpa only [long, mul_one] using m.sourceLimit_keep_mul_of_shell ν h x b (LocalObs.const 1)

/-- Avoiding the marks in the source component gives the mean surviving
correlation under the vacuum disclosure law. -/
theorem long_eq_of_shell (x b : Site) : m.long x b = m.avg (fun W => survivalLimit W x b) := by
  rw [m.long_eq_source ν h]
  simp only [sourceLimit_avoids_of_shell ν h]

theorem long_nonneg_of_shell (x b : Site) : 0 ≤ m.long x b :=
  sourceLimit_nonneg_of_shell ν h x b m.localObs_keep m.keep_nonneg

private theorem first_eq_source (x b y : Site) :
    m.first x b y = m.avg (fun W => sourceLimit x b (fun K => avoids W K * visits y K)) :=
  m.sourceLimit_keep_mul_of_shell ν h x b (LocalObs.visits y)

/-- The original short correlation times the surviving long one controls
the first marked visit. -/
theorem first_le_of_shell (x b y : Site) :
    m.first x b y ≤ spinCorrelation ν (y - x) * m.long y b := by
  rw [m.first_eq_source ν h, m.long_eq_source ν h, ← m.avg_const_mul]
  exact m.avg_mono fun W _ => sourceLimit_avoid_first_le_of_shell ν h W x b y

/-- The two orders of visits each retain their own marked long factor. -/
theorem second_le_of_shell (x b y z : Site) :
    m.second x b y z ≤ spinCorrelation ν (y - x) * spinCorrelation ν (z - y) * m.long z b +
      spinCorrelation ν (z - x) * spinCorrelation ν (y - z) * m.long y b := by
  rw [second, m.sourceLimit_keep_mul_of_shell ν h x b ((LocalObs.visits y).mul (LocalObs.visits z)),
    m.long_eq_source ν h, m.long_eq_source ν h, ← m.avg_const_mul, ← m.avg_const_mul,
    ← m.avg_add]
  exact m.avg_mono fun W _ => sourceLimit_avoid_second_le_of_shell ν h W x b y z

private def fixedLoss (ν : CriticalState) (x b y : Site) (W : Finset Site) : ℝ :=
  spinCorrelation ν (y - x) * sourceLimit y b (avoids W) -
    sourceLimit x b (fun K => avoids W K * visits y K)

private theorem loss_eq (x b y : Site) :
    spinCorrelation ν (y - x) * m.long y b - m.first x b y =
      m.avg (fixedLoss ν x b y) := by
  rw [m.long_eq_source ν h, m.first_eq_source ν h, ← m.avg_const_mul]
  exact (map_sub m.avg _ _).symm

/-- Increment of the short-correlation loss under independent marking.
The earlier long factor is independent of the new marks. No independence
between the two surviving correlations is used. -/
theorem loss_le_of_shell (m' : Mark) (x b y : Site) :
    spinCorrelation ν (y - x) * (m.union m').long y b - (m.union m').first x b y ≤
      spinCorrelation ν (y - x) * m.long y b - m.first x b y +
      m.long y b * m'.charge (fun w => spinCorrelation ν (w - x) * spinCorrelation ν (y - w)) := by
  let c (w : Site) := spinCorrelation ν (w - x) * spinCorrelation ν (y - w)
  rw [(m.union m').loss_eq ν h, m.loss_eq ν h, m.long_eq_source ν h, avg_union]
  calc
    _ ≤ m.avg (fun W => fixedLoss ν x b y W + sourceLimit y b (avoids W) * m'.charge c) := by
      refine m.avg_mono fun W _ => ?_
      calc
        _ ≤ m'.avg (fun U => fixedLoss ν x b y W +
            sourceLimit y b (avoids W) * (∑ w ∈ U, c w)) :=
          m'.avg_mono fun U _ => sourceLimit_avoid_loss_le_of_shell ν h W U x b y
        _ = _ := by rw [m'.avg_add, m'.avg_const, m'.avg_const_mul]; rfl
    _ = _ := by
      rw [m.avg_add]
      simp_rw [mul_comm _ (m'.charge c)]
      rw [m.avg_const_mul, mul_comm (m'.charge c)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark

end
