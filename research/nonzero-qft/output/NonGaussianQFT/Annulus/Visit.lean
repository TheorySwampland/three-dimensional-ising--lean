module

public import NonGaussianQFT.Annulus.VisitBasic
public import NonGaussianQFT.Annulus.VisitLimit

/-!
# Visit bounds with random marks

Average first over the previously disclosed marks, then over an independent
set of new marks. The error in the short correlation is charged only to
the new marks, with the earlier long mass as its coefficient.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark

open Grid

variable (m : Mark) (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
include h

/-- Interchange a finite marking experiment and a local source observable. -/
theorem sourceLimit_keep_mul (x b : Site) {F : Obs} (hf : LocalObs F) :
    sourceLimit x b (fun K => m.keep K * F K) =
      m.avg (fun W => sourceLimit x b (fun K => avoids W K * F K)) := by
  induction m with
  | fixed W => rfl
  | mix p hp hp' a c ha hc =>
    have he (K : Finset Site) : (mix p hp hp' a c).keep K * F K =
        p * (a.keep K * F K) + (1 - p) * (c.keep K * F K) := by
      simp only [keep, avg_mix, add_mul, mul_assoc]
    simp only [he, sourceLimit_add ν h x b ((a.localObs_keep.mul hf).const_mul p)
      ((c.localObs_keep.mul hf).const_mul (1 - p)),
      sourceLimit_const_mul ν h x b p (a.localObs_keep.mul hf),
      sourceLimit_const_mul ν h x b (1 - p) (c.localObs_keep.mul hf), ha, hc, avg_mix]

private theorem long_eq_source (x b : Site) :
    m.long x b = m.avg (fun W => sourceLimit x b (avoids W)) := by
  simpa only [long, mul_one] using m.sourceLimit_keep_mul ν h x b (LocalObs.const 1)

/-- Avoiding the marks in the source component gives the mean surviving
correlation under the vacuum disclosure law. -/
theorem long_eq (x b : Site) : m.long x b = m.avg (fun W => survivalLimit W x b) := by
  rw [m.long_eq_source ν h]
  simp only [sourceLimit_avoids ν h]

theorem long_nonneg (x b : Site) : 0 ≤ m.long x b :=
  sourceLimit_nonneg ν h x b m.localObs_keep m.keep_nonneg

theorem long_le (x b : Site) : m.long x b ≤ spinCorrelation ν (b - x) :=
  (sourceLimit_mono ν h x b m.localObs_keep (LocalObs.const 1) m.keep_le_one).trans_eq
    (sourceLimit_one ν h x b)

private theorem first_eq_source (x b y : Site) :
    m.first x b y = m.avg (fun W => sourceLimit x b (fun K => avoids W K * visits y K)) :=
  m.sourceLimit_keep_mul ν h x b (LocalObs.visits y)

/-- The original short correlation times the surviving long one controls
the first marked visit. -/
theorem first_le (x b y : Site) :
    m.first x b y ≤ spinCorrelation ν (y - x) * m.long y b := by
  rw [m.first_eq_source ν h, m.long_eq_source ν h, ← m.avg_const_mul]
  exact m.avg_mono fun W _ => sourceLimit_avoid_first_le ν h W x b y

/-- The two orders of visits each retain their own marked long factor. -/
theorem second_le (x b y z : Site) :
    m.second x b y z ≤ spinCorrelation ν (y - x) * spinCorrelation ν (z - y) * m.long z b +
      spinCorrelation ν (z - x) * spinCorrelation ν (y - z) * m.long y b := by
  rw [second, m.sourceLimit_keep_mul ν h x b ((LocalObs.visits y).mul (LocalObs.visits z)),
    m.long_eq_source ν h, m.long_eq_source ν h, ← m.avg_const_mul, ← m.avg_const_mul,
    ← m.avg_add]
  exact m.avg_mono fun W _ => sourceLimit_avoid_second_le ν h W x b y z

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
theorem loss_le (m' : Mark) (x b y : Site) :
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
          m'.avg_mono fun U _ => sourceLimit_avoid_loss_le ν h W U x b y
        _ = _ := by rw [m'.avg_add, m'.avg_const, m'.avg_const_mul]; rfl
    _ = _ := by
      rw [m.avg_add]
      simp_rw [mul_comm _ (m'.charge c)]
      rw [m.avg_const_mul, mul_comm (m'.charge c)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark
end
