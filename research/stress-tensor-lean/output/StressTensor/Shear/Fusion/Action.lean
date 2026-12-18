module

public import StressTensor.Shear.Fusion.Probe
import UniqueCFT.Conformal.Diamond.Scale
import Mathlib.Tactic.Ring

/-! Exact similarity, mirror and spin actions on a pair of magnetic
probes. These are statements in the ambient L² space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open MeasureTheory Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : Lower.Magnetic μ Δ)

theorem sample_transport (Δ : ℝ) (c : Point 2) (hr : 0 < r)
    (ω : TemperedField) (f : RealTest) :
    UniqueCFT.Radial.sample Δ (-Real.log r) (shift c ω) f = r ^ Δ * ω (transport c hr f) := by
  rw [UniqueCFT.Radial.sample_apply,shift_apply, ← smul_eq_mul, ← map_smul]
  apply congrArg ω
  ext y
  rw [SchwartzMap.compSubConstCLM_apply,neg_neg,UniqueCFT.Diamond.scaleTest_apply,
    smul_apply,smul_eq_mul,transport_apply,Real.exp_neg,Real.exp_log hr,
    ← Real.rpow_def_of_pos hr,Real.rpow_sub hr,Real.rpow_ofNat]
  ring

theorem vector_transport (c : Point 2) (hr : 0 < r) (f g : RealTest) :
    place hμ hm.scale c r (hm.vector f g) =
      r^(2*Δ) • hm.vector (transport c hr f) (transport c hr g) := by
  apply Lp.ext
  have ht := (move_ae hm.scale (-Real.log r) (hm.vector f g)).trans
    ((sample_preserving hm.scale _).quasiMeasurePreserving.ae_eq_comp (hm.vector_ae f g))
  refine ((shift_ae hμ c _).trans
    ((shift_preserving hμ c).quasiMeasurePreserving.ae_eq_comp ht)).trans ?_
  filter_upwards [Lp.coeFn_smul (r^(2*Δ)) (hm.vector (transport c hr f) (transport c hr g)),
    hm.vector_ae (transport c hr f) (transport c hr g)] with ω hω hω'
  rw [hω,Pi.smul_apply,hω']
  simp only [Function.comp_apply,sample_transport Δ c hr,smul_eq_mul]
  rw [show 2*Δ = Δ+Δ by ring, Real.rpow_add hr]
  ring

theorem vector_reflect (y : Point 2) (f g : RealTest) :
    reflectLp hμ y (hm.vector f g) = hm.vector ((mirror y).pull f) ((mirror y).pull g) := by
  apply Lp.ext
  exact ((reflectLp_ae hμ y _).trans
    (((mirror y).preserving hμ).quasiMeasurePreserving.ae_eq_comp
      (hm.vector_ae f g))).trans (hm.vector_ae _ _).symm

theorem vector_spin (f g : RealTest) :
    spinLp hμ (hm.vector f g) = hm.vector f g := by
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (hm.vector_ae f g))).trans ?_
  refine EventuallyEq.trans ?_ (hm.vector_ae f g).symm
  exact Eventually.of_forall fun ω => neg_mul_neg (ω f) (ω g)

theorem vector_swap (f g : RealTest) :
    hm.vector f g = hm.vector g f := by
  apply Lp.ext
  refine (hm.vector_ae f g).trans (EventuallyEq.trans ?_ (hm.vector_ae g f).symm)
  exact Eventually.of_forall fun ω => mul_comm (ω f) (ω g)

end StressTensor.Shear.Fusion
end
