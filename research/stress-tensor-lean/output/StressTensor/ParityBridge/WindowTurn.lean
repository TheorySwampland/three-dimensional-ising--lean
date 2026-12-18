module

public import StressTensor.ParityBridge.WindowBase
import UniqueCFT.Model.Report.Null.AnnulusAction

/-! Exact transformation of the mollified orbit readings by the
third-axis mirror and the exchange of the first two axes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Radial UniqueCFT.Coupling StressTensor.Separation
open StressTensor.Orbit (Seed bump bump_apply smooth smoothSum smooth_eq_integral)

variable {d : Fin 4} {R : ℝ} {f : Point 2 → ℝ}
    {v : Point 2} {e : Equiv.Perm (Fin 4)}

theorem bump_pull (r : Seed) (t : ℝ) (ht : 0 < t) (v x : Point 2) :
    (mirror v).pull (bump r t ht x) = bump r t ht ((mirror v).motion x) := by
  ext y
  rw [Rigid.pull_apply, bump_apply, bump_apply]
  refine congrArg (_ * ·) (r.radial ?_)
  rw [← mirror_radius v (t⁻¹ • ((mirror v).motion y - x)), mirror_smul, mirror_sub, mirror_twice]

theorem Window.smooth_turn (hw : Window d R f) (hv : Turn v e) (r : Seed)
    (t : ℝ) (ht : 0 < t) (g a : Fin 4) (ω : TemperedField) :
    smooth r t ht g a R f ((mirror v).sample ω) =
    smooth r t ht (e g) (e a) R (f ∘ (mirror v).motion) ω := by
  rw [smooth_eq_integral _ _ _ _ _ _ _ hw.support,
    smooth_eq_integral _ _ _ _ _ _ _ (hw.turn hv).support]
  let F := fun x : Point 2 => f ((mirror v).motion x) *
    (ω (bump r t ht (act (e g) x)) * ω (bump r t ht (act (e a) x)))
  refine Eq.trans ?_ ((UniqueCFT.Report.Null.mirror_volume v).integral_comp
    (mirror v).motion.measurableEmbedding F)
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [F, mirror_twice, Rigid.sample_apply, bump_pull, hv.act]

theorem Window.smoothSum_turn (hw : Window d R f) (hv : Turn v e) (r : Seed)
    (t : ℝ) (ht : 0 < t) :
    smoothSum r t ht d R f ∘ (mirror v).sample =
      smoothSum r t ht (e d) R (f ∘ (mirror v).motion) := by
  funext ω
  simp only [Function.comp_apply, smoothSum]
  exact Fintype.sum_equiv e _ _ fun g => by rw [hw.smooth_turn hv, hv.op]

end StressTensor.Cone
end
