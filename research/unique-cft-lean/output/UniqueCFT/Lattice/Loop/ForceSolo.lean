module

public import UniqueCFT.Lattice.Loop.ForceAnnulus
public import UniqueCFT.Selection.Loop.Isolated
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The unaveraged isolated error used in physical loop tests is
controlled by the same finite-arm estimate as angular transport. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep Entropy.Sweep.Shoulder
open WingMotion FiniteArm

variable {ν : CriticalState} {α η c D K A β : ℝ}

theorem FarArmBound.solo (h : FarArmBound ν α η c D K A)
    (hα : 0 < α) (hη : η < π) (hc : 0 < c) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hb : 2 * β ∈ Ioc 0 η) (t : ℝ) :
    Weighted α (fun s => soloError (planeEntropy ν) (exp s) β) t ∧
    smooth α (fun s => soloError (planeEntropy ν) (exp s) β) t ≤
      64*A*(2*β)^(1/32:ℝ)*(1+armReading ν α 1 t) + (K+1)*tipMean ν α c (2*β) t := by
  have hs := planeStripEntropy ν
  have he := planeExteriorDecay ν
  have hf := planeEntropy_horizontalFlip ν
  have hp : 2 * β ∈ Ioo 0 π := ⟨hb.1,hb.2.trans_lt hη⟩
  have hu : 2 * β / 4 ≤ 1 := by linarith only [hp.2,pi_lt_four]
  have hb' : β ∈ Ioo 0 π := ⟨by linarith only [hp.1],by linarith only [hp.1,hp.2]⟩
  refine h.control hα hη hc hK hA hb t (measurable_soloError hs measurable_exp measurable_const)
    (fun s => soloError_nonneg hs hf he (exp_pos _) hb'.1 hb'.2) ?_
  intro u hi
  have hx := arc_bound hs he (exp_pos u) hp hu (armLength_measurable D)
    (fun b h' => mul_nonneg hD (rpow_nonneg h'.1.le _)) hi
  have hz := arc_integrable hs (exp u) β (half_pos hb'.1).le
  change (∫ θ in Ioc 0 (β/2), arc (planeEntropy ν) (exp u) β θ -
    Inner.fullCharge (planeEntropy ν) (exp u) θ) ≤ _
  rw [integral_sub hz (charge_integrable hs _ _)]
  unfold Sector.error at hx
  simp only [Sector.sumError,smallCharge,shellLog,show 2 * β / 2 = β by ring,
    show 2 * β / 4 = β / 2 by ring] at hx ⊢
  linarith only [hx]

end UniqueCFT.Selection.Loop
end
