module

public import UniqueCFT.Selection.FiniteArm.Fatou
public import UniqueCFT.Lattice.ContactTransfer.Net
public import UniqueCFT.Lattice.Loop.Time

/-!
# Averaged positive secants on the original lattice

All secants here are read from the actual half-infinite straight-arm
cost. Their logarithmic averages are finite by domination by the
unsmoothed straight slope. The limiting field needs no such bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.FiniteArm Sweep
open QFTModel.Ising3D ContactTransfer

variable {ν : CriticalState} {α v : ℝ}

private theorem nested_measurable {S : Finset Sweep.Site → ℝ} {b : ℝ} (hb : SiteBound S b)
    {A : ℝ → Set ℂ} (hw : ∀ r, Window (A r)) (hm : Monotone A) :
    Measurable (fun r => average S (A r)) := by
  have hv : Monotone (fun r => volume.real (A r)) :=
    fun _ y h => measureReal_mono (hm h) (hw y).bounded.measure_lt_top.ne
  have hh : Antitone (fun r => average S (A r) - volume.real (A r) * b) := by
    intro r s hrs
    linarith only [average_sub_le_of_subset hb (hw r) (hw s) (hm hrs)]
  simpa only [Pi.add_def,sub_add_cancel] using hh.measurable.add (hv.measurable.mul_const b)

/-- Original-lattice reading before smoothing. -/
def latticeSecant (ν : CriticalState) (v t : ℝ) :=
  excess (planeEntropy ν) (exp t) (v * exp t) / v

/-- The original-lattice pair reading and straight-arm readings have
the same logarithmic averaging convention. -/
def pairReading (ν : CriticalState) (α : ℝ) := smooth α (pairLog (planeEntropy ν))
def armReading (ν : CriticalState) (α v : ℝ) := smooth α (latticeSecant ν v)

theorem latticeSecant.measurable (ν : CriticalState) (hv : 0 ≤ v) :
    Measurable (latticeSecant ν v) := by
  have h := planeStripEntropy ν
  have hc : Measurable (fun t => Sweep.cost (planeEntropy ν) (exp t) (v * exp t)) := by
    apply nested_measurable h.site (fun _ => window_tube _ _ _)
    intro t s hts z hz
    obtain ⟨x,hx,hz⟩ := (mem_tube_iff_exists (mul_nonneg hv (exp_pos t).le)).mp hz
    have he := exp_le_exp.mpr hts
    exact (mem_tube_iff_exists (mul_nonneg hv (exp_pos s).le)).mpr
      ⟨x,⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left he hv)⟩,hz.trans_le he⟩
  have hd : Measurable (fun t => diskCost (planeEntropy ν) (exp t)) :=
    nested_measurable h.site (A := fun t => Metric.ball 0 (exp t))
      (fun _ => window_ball _ _) (fun _ _ ht => Metric.ball_subset_ball (exp_le_exp.mpr ht))
  have hl : Monotone (fun t => lineRate (planeEntropy ν) (exp t)) := by
    intro t s hts
    dsimp only
    rw [← stripRate_eq_lineRate h.submod h.translate h.nonneg h.site (exp_pos t).le,
      ← stripRate_eq_lineRate h.submod h.translate h.nonneg h.site (exp_pos s).le]
    exact h.monotone (mul_pos two_pos (exp_pos t)) (mul_pos two_pos (exp_pos s))
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hts) two_pos.le)
  exact ((hc.sub hd).sub ((measurable_const.mul continuous_exp.measurable).mul
    hl.measurable)).div_const _

theorem latticeSecant.bounds (ν : CriticalState) (hv : 0 < v) (t : ℝ) :
    latticeSecant ν v t ∈ Icc 0 (straightLog (planeEntropy ν) t) := by
  have h := ((planeStripEntropy ν).straightSweep (exp_pos t)).excess_bounds
    (v*exp t) (mul_pos hv (exp_pos _)).le
  refine ⟨div_nonneg h.1 hv.le, (div_le_iff₀ hv).mpr (h.2.trans_eq ?_)⟩
  rw [straightLog]
  ring

theorem latticeSecant.weighted (ν : CriticalState) (hα : 0 < α) (hv : 0 < v) (t : ℝ) :
    Weighted α (latticeSecant ν v) t := by
  have hm : Measurable (fun s => timeKernel α s * latticeSecant ν v (t+s)) := (measurable_kernel α).mul
    ((measurable ν hv.le).comp (measurable_const.add measurable_id))
  apply ((planeStraightSmooth ν hα).1 t).mono' hm.aestronglyMeasurable
  filter_upwards with s
  change ‖timeKernel α s * latticeSecant ν v (t + s)‖ ≤ _
  have h := bounds ν hv (t+s)
  rw [Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg hα s) h.1)]
  exact mul_le_mul_of_nonneg_left h.2 (timeKernel_nonneg hα s)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {t : ℕ → ℝ}

/-- The arm read from the full spatial net. -/
def netArm (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (R : ℝ) :=
  armLimit (netContact Ω M R)

/-- Interior trials for each finite second arm suffice. The second arm
is exhausted at each fixed positive first length before applying Fatou. -/
theorem netArm.lower (ν : CriticalState) (hΩ : ‖Ω‖ = 1)
    (ht : Tendsto t atTop atTop)
    (hd : ∀ᵐ s, Law (netContact Ω M (exp s)))
    (htest : ∀ᵐ s, NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s))
    (hv : 0 < v) :
    ∀ᵐ s, ∀ z < secant (netArm Ω M (exp s)) (exp s) v,
      ∀ᶠ j in atTop, z < latticeSecant ν v (t j+s) := by
  have hN := tendsto_exp_atTop.comp ht
  have h := planeStripEntropy ν
  filter_upwards [hd,htest] with s hs hp z hz
  have hu := mul_pos hv (exp_pos s)
  have hl : z * v < armLimit (netContact Ω M (exp s)) (v*exp s) := (lt_div_iff₀ hv).mp hz
  obtain ⟨w,hw,hw'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((hs.tendsto_limit hu.le).eventually_const_lt hl)).exists
  filter_upwards [hp.eventually_lt_contact ν hΩ (exp_pos s) hu.le hw
    tendsto_const_nhds hN hw'] with j hj
  rw [latticeSecant, lt_div_iff₀ hv, exp_add, mul_left_comm v]
  exact hj.trans_le (contact_le_excess h.submod h.translate h.nonneg _
    (mul_pos (exp_pos _) hu).le (mul_nonneg (exp_pos _).le hw))

theorem netArm.transfer (ν : CriticalState) (hΩ : ‖Ω‖ = 1)
    (ht : Tendsto t atTop atTop)
    (hd : ∀ᵐ s, Law (netContact Ω M (exp s)))
    (htest : ∀ᵐ s, NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s))
    (hα : 0 < α) (hF : Arms α (netArm Ω M)) (hv : 0 < v)
    {z : ℝ} (hz : z < armMean α (netArm Ω M) v) :
    ∀ᶠ j in atTop, z ≤ smooth α (latticeSecant ν v) (t j) :=
  hF.transfer hα hv (latticeSecant.weighted ν hα hv)
    (fun u => (latticeSecant.bounds ν hv u).1)
    (lower ν hΩ ht hd htest hv) hz

end UniqueCFT.Selection.FiniteArm
end
