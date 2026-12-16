module

public import UniqueCFT.Lattice.Loop.ForcePenalty
public import UniqueCFT.Selection.PotentialDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reduction of the angular price to a single isolated wedge. The
remaining inequality refers to one actual radius, one opening and
the straight-arm charge. It is independent of the reference square
and of the angular test exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Filter Real QFTModel.Ising3D Entropy.Sweep WingMotion FiniteArm

variable (ν : CriticalState) {α η c K L : ℝ}

def tipMean (α c β t : ℝ) :=
  ∫ z, capCharge c (1/12) β 1 z.2 * capSignal ν α t z ∂capLaw

def SingleBound (α η c K L : ℝ) : Prop :=
  ∀ β ∈ Ioc 0 η, ∀ t, Weighted α (discLog (planeEntropy ν) β) t ∧
    smooth α (discLog (planeEntropy ν) β) t ≤
      L * β ^ (1 / 32 : ℝ) * (1 + armReading ν α 1 t) + K * tipMean ν α c β t

private theorem charge_product {ε u : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hu : u ∈ Ioc 0 1) (θ : ℝ) :
    capCharge c (1/12) (ε*u) 1 θ = capCharge c (1/12) ε u θ := by
  unfold capCharge farCharge nearCharge
  simp only [farCharge.region (mul_pos hε hu.1) hc le_rfl,farCharge.region hε hc hu.2,
    mul_one,mul_div_right_comm ε u θ]

theorem tipMean_product {ε u : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hu : u ∈ Ioc 0 1) (α t : ℝ) :
    tipMean ν α c (ε * u) t =
      ∫ z, capCharge c (1/12) ε u z.2 * capSignal ν α t z ∂capLaw := by
  simp only [tipMean,charge_product hc hε hu]

theorem residual_slice (P : AngularProfile) (g : Shoulder.Balance (planeEntropy ν) P.η)
    (hP : P.U = loopProfile (planeEntropy ν) (planeForce ν))
    {ε : ℝ} (hε : ε ∈ Ioc 0 P.η) (t : ℝ)
    (hi : ∀ β ∈ Ioc 0 P.η, Weighted P.α (discLog (planeEntropy ν) β) t) :
    ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      angleSlice P.α P.a P.b t (residual ν P ε) u ≤ discFactor P.α P.a P.b *
        smooth P.α (discLog (planeEntropy ν) (ε * u)) t := by
  have := labelSquare.probability P.bounds.width
  have : SFinite (radiusLaw P.a P.b) := by unfold radiusLaw observationLaw; infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod (residual_le ν P g hP hε),
    ae_restrict_mem measurableSet_Ioc] with u hu hb
  have hβ : ε * u ∈ Ioc 0 P.η :=
    ⟨mul_pos hε.1 hb.1,(mul_le_of_le_one_right hε.1.le hb.2).trans hε.2⟩
  obtain ⟨hf,hh⟩ := pair_average (planeStripEntropy ν) P.kernel P.bounds.width
    ⟨hβ.1,hβ.2.trans_lt g.angle⟩ (hi _ hβ)
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      timeKernel P.α (z.2-t) * residual ν P ε (u,z)) :=
    ((measurable_kernel _).comp (measurable_snd.sub measurable_const)).mul
      ((residual_measurable ν P ε).comp (measurable_const.prodMk measurable_id))
  have he : ∀ᵐ z ∂radiusLaw P.a P.b, timeKernel P.α (z.2 - t) * residual ν P ε (u,z) ≤
      discPair (planeEntropy ν) P.α P.a P.b (ε*u) t z :=
    hu.mono fun _ hz => mul_le_mul_of_nonneg_left hz (timeKernel_nonneg P.kernel _)
  exact (integral_mono_ae (hf.mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun _ => mul_nonneg (timeKernel_nonneg P.kernel _) (le_max_left _ _)) he)
    hf he).trans hh

theorem SingleBound.square (P : AngularProfile) (h : SingleBound ν P.α P.η c K L)
    (g : Shoulder.Balance (planeEntropy ν) P.η)
    (hP : P.U = loopProfile (planeEntropy ν) (planeForce ν))
    (hc : 0 < c) (hL : 0 ≤ L) :
    WedgeBound ν P c (discFactor P.α P.a P.b * K) (discFactor P.α P.a P.b * L) := by
  intro ε hε t
  filter_upwards [residual_slice ν P g hP hε t (fun β hb => (h β hb t).1),
    ae_restrict_mem measurableSet_Ioc] with u hu hb
  have hβ : ε * u ∈ Ioc 0 P.η :=
    ⟨mul_pos hε.1 hb.1,(mul_le_of_le_one_right hε.1.le hb.2).trans hε.2⟩
  have he := (h _ hβ t).2
  rw [tipMean_product ν hc hε.1 hb] at he
  have hn (s : ℝ) : 0 ≤ latticeSecant ν 1 s := (latticeSecant.bounds ν zero_lt_one s).1
  have hj : 0 ≤ 1 + armReading ν P.α 1 t :=
    add_nonneg zero_le_one (smooth_nonneg P.kernel hn t)
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hβ.1.le (mul_le_of_le_one_right hε.1.le hb.2)
      (by norm_num : (0 : ℝ) ≤ 1/32)) hL) hj
  exact hu.trans ((mul_le_mul_of_nonneg_left (he.trans (add_le_add_left hp _))
    (discFactor_pos _ _ _).le).trans_eq (by ring))

end UniqueCFT.Selection.Loop
end
