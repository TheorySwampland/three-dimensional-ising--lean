module

public import UniqueCFT.Lattice.Loop.ForceBoxIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! A single physical radius variation at each uniform opening gives
both partial derivatives of the smoothed angular table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Filter Real QFTModel.Ising3D Entropy.Sweep
open scoped ENNReal

variable {ν : CriticalState} {P : AngularProfile} {α p F η ε a b : ℝ}

theorem physicalAngle_symmetric (g : Shoulder.Balance (planeEntropy ν) η)
    (he : ε ∈ Ioc 0 η) (x y : ℝ) :
    physicalAngle ν (x,y) ε = physicalAngle ν (y,x) ε := by
  simp only [physicalAngle,loopProfile,planeForce]
  rw [g.symmetric (exp_pos x) (exp_pos y) he,add_comm (exp x),add_comm (diskLog _ x)]

theorem radiusAverage_symmetric (g : Shoulder.Balance (planeEntropy ν) η)
    (he : ε ∈ Ioc 0 η) (ρ : ℝ → ℝ) (α t x y : ℝ) :
    radiusAverage α (angularAt ρ (physicalAngle ν) ε) t (x,y) =
    radiusAverage α (angularAt ρ (physicalAngle ν) ε) t (y,x) := by
  refine integral_congr_ae (.of_forall fun v => congrArg (timeKernel α (t-v) * ·) ?_)
  change angleAverage ρ (physicalAngle ν (v+x,v+y)) ε =
    angleAverage ρ (physicalAngle ν (v+y,v+x)) ε
  rw [angleAverage,angleAverage,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  rw [physicalAngle_symmetric g (box_scaled he hw)]

private theorem uniform_loss {f : ℝ → ℝ} (hab : a < b) (hi : IntegrableOn f (Ioc a b)) :
    Integrable f (uniformLabel a b) := by
  rw [uniformLabel,integrable_inv_smul_measure (ENNReal.ofReal_pos.mpr
    (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top]
  exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hi

theorem FilletVariation.identity (h : FilletVariation ν P.η)
    (hf : ForceControl (planeForce ν) P.η F)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hs : P.η ≤ 1) (hp : P.p < 1)
    (hu : P.U = physicalAngle ν) (hρ : P.ρ = powerDensity P.p) :
    RadiusIdentity ν P := by
  intro ε he t
  have hη : P.η ≤ π/2 := by linarith only [hs,pi_gt_three]
  have hw := P.bounds.width
  have := uniformLabel.probability hw
  have hj {a b : ℝ} := h.primitive (a := a) (b := b) hf g hη hs P.kernel P.density.pos hp he t
  obtain ⟨hl,hr,_⟩ := pairWork_split ν P hf g hη hp he t
  have hi : Integrable (fun x => π/2 * freeMean ν P.α P.p ε (t+x)) (uniformLabel P.a P.b) := by
    obtain ⟨y,hy⟩ := hl.prod_left_ae.exists
    have hg := uniform_loss hw (hj y hw.le).1
    refine (hg.sub (hy.const_mul π)).congr (.of_forall fun x => ?_)
    exact add_sub_cancel_right _ _
  refine ⟨fun z => paidSlope ν P.α P.p ε t z.1 z.2,
    fun z => paidSlope ν P.α P.p ε t z.2 z.1,?_,.of_forall fun _ => ⟨rfl,rfl⟩⟩
  rw [hu,hρ]
  refine RadiusDerivatives.of_primitive hw
    ((hi.comp_fst (uniformLabel P.a P.b)).add (hl.const_mul π))
    ((hi.comp_snd (uniformLabel P.a P.b)).add (hr.const_mul π)) ?_ ?_
  · exact fun y _ _ hx => (hj y hx.1).2
  intro x _ y hy
  rw [radiusAverage_symmetric g he _ _ _ x y,radiusAverage_symmetric g he _ _ _ x P.a]
  exact (hj x hy.1).2

end UniqueCFT.Selection.Loop
end
