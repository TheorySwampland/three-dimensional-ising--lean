module

public import UniqueCFT.Lattice.Loop.ForceTip
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An estimate at one edge of a dyadic angular sector suffices for
the whole isolated-wedge error. The comparison arm has finite length
at every positive edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion FiniteArm

def armLength (D b : ℝ) := D * b ^ (-(1/3) : ℝ)

theorem armLength_measurable (D : ℝ) : Measurable (armLength D) :=
  measurable_const.mul (measurable_id.pow_const _)

/-- The original isolated opening is β/2. The annular reference
integral is stored with its factor β inside the angular weight. -/
def FarArmBound (ν : CriticalState) (α η c D K A : ℝ) : Prop :=
  ∀ β ∈ Ioc 0 η, ∀ b ∈ Ioc 0 (β/4), ∀ t,
    Weighted α (shellLog (planeEntropy ν) (armLength D) β b) t ∧
    smooth α (shellLog (planeEntropy ν) (armLength D) β b) t ≤
      b ^ (1 / 32 : ℝ) * (A * (1 + armReading ν α 1 t)) +
      b * (K / β * smooth α (farLog ν c β) t)

variable {ν : CriticalState} {α η c D K A β : ℝ}

private theorem collect {B X Y : ℝ} (hb : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    2 / (1 / 32) * (β / 4) ^ (1 / 32 : ℝ) * (A * B) + 2 * (β / 4) * (K / β * X) + Y ≤
      64 * A * β ^ (1 / 32 : ℝ) * B + (K + 1) * (X + 2 * Y) := by
  have ht := rpow_le_rpow (by positivity : 0 ≤ β/4)
    (by linarith only [hb] : β/4 ≤ β) (by norm_num : (0:ℝ) ≤ 1/32)
  have he : 2 * (β/4) * (K / β * X) = K * X / 2 := by field_simp; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hA hB),hX,hY,
    mul_nonneg hK hX,mul_nonneg hK hY]

/-- The discrepancy and the full isolated deficit have a common
nonnegative majorant after angular summation. -/
theorem FarArmBound.control {f : ℝ → ℝ} (h : FarArmBound ν α η c D K A)
    (hα : 0 < α) (hη : η < π) (hc : 0 < c) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hb : β ∈ Ioc 0 η) (t : ℝ) (hf : Measurable f) (hn : ∀ u, 0 ≤ f u)
    (hupp : ∀ u, IntegrableOn
      (fun b => 2/b * shellLog (planeEntropy ν) (armLength D) β b u) (Ioc 0 (β/4)) →
      f u ≤ Sector.sumError (β/4) (shellLog (planeEntropy ν) (armLength D) β) u +
        smallCharge (planeEntropy ν) β u) :
    Weighted α f t ∧ smooth α f t ≤
      64 * A * β ^ (1/32 : ℝ) * (1 + armReading ν α 1 t) +
      (K+1) * tipMean ν α c β t := by
  have hp : β ∈ Ioo 0 π := ⟨hb.1,hb.2.trans_lt hη⟩
  have ht : 0 ≤ β / 4 := div_nonneg hp.1.le (by norm_num)
  have hu : β / 4 ≤ 1 := by linarith only [hp.2,pi_lt_four]
  have hs := planeStripEntropy ν
  have hm := armLength_measurable D
  obtain ⟨hslice,hi,hbnd⟩ := Sector.time hα ht (by norm_num : (0:ℝ) < 1/32)
    (shellLog_measurable hs hm β) (fun b h => shellLog_nonneg _ _ _ h.1)
    (fun b h' => h β hb b h' t)
  obtain ⟨_,hi',he⟩ := tipMean_parts ν hα hc hp hu t
  have hj := Integrable.add hi hi'
  have hle : ∀ᵐ v, timeKernel α v * f (t+v) ≤
      timeKernel α v * Sector.sumError (β/4) (shellLog (planeEntropy ν) (armLength D) β) (t+v) +
      timeKernel α v * smallCharge (planeEntropy ν) β (t+v) := by
    filter_upwards [hslice] with v hv
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (hupp (t+v) hv) (timeKernel_nonneg hα v)
  have hw : Weighted α f t := by
    apply hj.mono_nonneg ((measurable_kernel α).mul
      (hf.comp (measurable_const.add measurable_id))).aestronglyMeasurable
    · exact .of_forall fun _ => mul_nonneg (timeKernel_nonneg hα _)
        (hn _)
    · exact hle
  have hx := smooth_nonneg hα (farLog_nonneg ν c hp.1) t
  have hy := smooth_nonneg hα (smallCharge_nonneg ν hp) t
  have hz : 0 ≤ 1 + armReading ν α 1 t :=
    add_nonneg zero_le_one (smooth_nonneg hα (fun s => (latticeSecant.bounds ν zero_lt_one s).1) t)
  refine ⟨hw,?_⟩
  rw [he]
  have h₁ := integral_mono_ae hw hj hle
  simp only [Pi.add_apply] at h₁
  rw [integral_add hi hi'] at h₁
  exact h₁.trans ((add_le_add_left hbnd _).trans (collect hp.1 hA hz hK hx hy))

theorem FarArmBound.single (h : FarArmBound ν α η c D K A)
    (hα : 0 < α) (hη : η < π) (hc : 0 < c) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    SingleBound ν α η c (K + 1) (64 * A) := by
  intro β hb t
  have hp : β ∈ Ioo 0 π := ⟨hb.1,hb.2.trans_lt hη⟩
  have hu : β / 4 ≤ 1 := by linarith only [hp.2,pi_lt_four]
  have hs := planeStripEntropy ν
  exact h.control hα hη hc hK hA hb t (discLog_measurable _ hb.1)
    (fun _ => discrepancy_nonneg hs (exp_pos _) hp.1 hp.2)
    (discLog_le hs (planeExteriorDecay ν) (planeEntropy_horizontalFlip ν) hp hu
      (armLength_measurable D) (fun b hb => mul_nonneg hD (rpow_nonneg hb.1.le _)))

end UniqueCFT.Selection.Loop
end
