module

public import UniqueCFT.Lattice.Loop.ForceJump
public import UniqueCFT.Lattice.Inner.Profile
public import UniqueCFT.Entropy.Inner.Parameter
public import UniqueCFT.Lattice.Loop.Time

/-! The cap remainder is the genuine straight-arm angular charge on
the critical plane, smoothed in logarithmic radius. Its total mass is
the straight reading, which supplies all integrability estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep

abbrev capLaw : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioo 0 (π / 2)))

variable (ν : CriticalState) {α p ε : ℝ}

def capSignal (α t : ℝ) (z : ℝ × ℝ) :=
  timeKernel α z.1 * Inner.fullProfile (planeEntropy ν) (exp (t + z.1)) z.2

def capMean (α p ε t : ℝ) :=
  ∫ z, capWeight p ε z.2 * capSignal ν α t z ∂capLaw

theorem capSignal_measurable (α t : ℝ) : Measurable (capSignal ν α t) :=
  ((measurable_kernel α).comp measurable_fst).mul (measurable_const.mul
    (Inner.measurable_fullCharge_params (planeStripEntropy ν)
      (continuous_exp.measurable.comp (measurable_const.add measurable_fst)) measurable_snd))

theorem fullProfile_nonneg {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 (π / 2)) :
    0 ≤ Inner.fullProfile (planeEntropy ν) r θ := by
  have ht : θ ∈ Ioo 0 π := ⟨hθ.1,hθ.2.trans (half_lt_self pi_pos)⟩
  have hs := planeEntropy_submodular ν
  have hb := planeEntropy_siteBound ν
  exact mul_nonneg two_pos.le (ge_of_tendsto (Inner.capCharge_tendsto hs hb hr ht)
    ((eventually_ge_atTop 0).mono fun _ hv => Inner.capCharge_nonneg hs hb hr hv ht))

theorem capSignal_nonneg (hα : 0 < α) (t : ℝ) :
    ∀ᵐ z ∂capLaw, 0 < z.2 ∧ 0 ≤ capSignal ν α t z := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := π / 2)))] with z hz
  exact ⟨hz.1,mul_nonneg (timeKernel_nonneg hα _) (fullProfile_nonneg ν (exp_pos _) hz)⟩

theorem capSignal_integrable (hα : 0 < α) (t : ℝ) : Integrable (capSignal ν α t) capLaw := by
  apply (integrable_prod_iff (capSignal_measurable ν α t).aestronglyMeasurable).mpr
  constructor
  · refine Eventually.of_forall fun v => ?_
    have h : IntegrableOn (Inner.fullProfile (planeEntropy ν) (exp (t + v))) (Ioo 0 (π/2)) := by
      simpa only [one_mul] using
        Inner.integrable_fullProfile (planeEntropy_siteBound ν) Inner.unitMask (exp (t + v))
    exact h.const_mul (timeKernel α v)
  · apply ((planeStraightSmooth ν hα).1 t).congr
    refine Eventually.of_forall fun v => ?_
    dsimp only [capSignal]
    rw [← FiniteArm.fullProfile_straight, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact (Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg hα _)
      (fullProfile_nonneg ν (exp_pos _) hθ))).symm

theorem capSignal_mass (hα : 0 < α) (t : ℝ) :
    (∫ z, capSignal ν α t z ∂capLaw) = smooth α (straightLog (planeEntropy ν)) t := by
  rw [integral_prod _ (capSignal_integrable ν hα t)]
  simp only [capSignal, integral_const_mul, FiniteArm.fullProfile_straight, smooth]

theorem capMean_integrable (hα : 0 < α) (hp : 0 < p) (hε : 0 < ε) (t : ℝ) :
    Integrable (fun z => capWeight p ε z.2 * capSignal ν α t z) capLaw := by
  have hm : Measurable (capWeight p ε) :=
    ((measurable_id.div_const _).pow_const _).min (measurable_const.div measurable_id)
  apply (capSignal_integrable ν hα t).mono_nonneg
    (((hm.comp measurable_snd).mul (capSignal_measurable ν α t)).aestronglyMeasurable)
  · filter_upwards [capSignal_nonneg ν hα t] with z hz
    exact mul_nonneg (capWeight.nonneg _ hε hz.1) hz.2
  · filter_upwards [capSignal_nonneg ν hα t] with z hz
    apply mul_le_of_le_one_left hz.2
    rcases le_total z.2 ε with h | h
    · exact (min_le_left _ _).trans
        (rpow_le_one (div_pos hz.1 hε).le ((div_le_one hε).mpr h) hp.le)
    exact (min_le_right _ _).trans ((div_le_one hz.1).mpr h)

theorem capMean_nonneg (hα : 0 < α) (p : ℝ) (hε : 0 < ε) (t : ℝ) :
    0 ≤ capMean ν α p ε t := by
  apply integral_nonneg_of_ae
  filter_upwards [capSignal_nonneg ν hα t] with z hz
  exact mul_nonneg (capWeight.nonneg _ hε hz.1) hz.2

theorem capMean_eq (hα : 0 < α) (hp : 0 < p) (hε : 0 < ε) (t : ℝ) :
    capMean ν α p ε t = smooth α (fun s => ∫ θ in Ioo 0 (π / 2),
      capWeight p ε θ * Inner.fullProfile (planeEntropy ν) (exp s) θ) t := by
  unfold capMean
  rw [integral_prod _ (capMean_integrable ν hα hp hε t)]
  simp only [capSignal, mul_left_comm (capWeight p ε _) (timeKernel α _),
    integral_const_mul, smooth]

end UniqueCFT.Selection.Loop
end
