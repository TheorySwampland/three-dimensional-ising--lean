module

public import StressTensor.Local.Fourier.Parity
public import StressTensor.Local.Fourier.Direction
public import StressTensor.Local.Fourier.Unit
public import StressTensor.Local.Fourier.Weak

/-! A finite-lattice identity. The axial conversion appears both inside
the phase and in front of the varying test. The optional constant gain
covers the infinitesimal scaling direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)
open scoped RealInnerProductSpace

def changed (a : ℝ) (v : Fin 3 → RealTest) (γ : ℝ) (φ : RealTest) :=
  Ward.discreteTest 0 a v φ + γ • φ

theorem gain_add (D : Finset Site) (b : Site → ℝ) (u : Site → Point 2) (γ : ℝ)
    (σ : SpinConfiguration) :
    Affine.rawDirection D b u (fun _ => γ) σ =
      Affine.rawDirection D b u 0 σ + γ • Affine.rawSignal D b σ := by
  ext i
  simp only [Affine.rawDirection, Affine.rawSignal, Affine.change, Pi.zero_apply,
    WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

variable (ν : CriticalState) (z : ℝ → NormalizationFactor) {s M : ℕ} {φ : RealTest}

theorem inner_signal (hs : 0 < s)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) (σ : SpinConfiguration) :
    ⟪sample s M φ, Affine.rawSignal (Affine.domain s M) (Affine.strength ν s) σ⟫ =
      factor ν z s * ((z (s:ℝ)⁻¹ : ℝ) * rawMagnetization (s:ℝ)⁻¹ σ φ) := by
  rw [sample_probe ν z hs, real_inner_smul_left]
  exact congrArg (factor ν z s * ·) (Ward.probe_signal (by positivity) (covered hs hφ)
    (fun i _ => (Affine.strength_pos ν _ hs i).ne') z 0 σ)

theorem inner_direction (hs : 0 < s) (A : Tensor) (γ : ℝ)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) (σ : SpinConfiguration) :
    ⟪sample s M φ, Affine.rawDirection (Affine.domain s M) (Affine.strength ν s)
      (Affine.velocity A 0) (fun _ => γ) σ⟫ =
      factor ν z s * ((z (s:ℝ)⁻¹ : ℝ) * rawMagnetization (s:ℝ)⁻¹ σ
        (changed (s:ℝ)⁻¹ (field M A) γ φ)) := by
  rw [gain_add, inner_add_right, real_inner_smul_right, inner_signal ν z hs hφ,
    sample_probe ν z hs, real_inner_smul_left, direction_eq hs]
  have h := Ward.probe_direction (covered hs hφ)
    (fun i _ => (Affine.strength_pos ν _ hs i).ne') z 0 0 (field M A) σ
  rw [Ward.spin_action_eq (by positivity)] at h
  rw [h, changed, map_add, map_smul, smul_eq_mul]
  ring

theorem cos_eq (hs : 0 < s) (A : Tensor) (γ : ℝ)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}) :
    (∫ y, Affine.score ν (Affine.domain s M) (Affine.strength ν s) (Affine.velocity A 0)
      (fun _ => γ) y * Real.cos ⟪y,sample s M φ⟫
      ∂reportLaw (Affine.prior ν (Affine.domain s M))
        (Affine.signal (Affine.domain s M) (Affine.strength ν s))) =
    -Real.exp (-‖sample s M φ‖ ^ 2 / 2) * (factor ν z s *
      pairing (rescaledFieldLaw ν (s:ℝ)⁻¹ (z (s:ℝ)⁻¹)) (factor ν z s • φ)
        (changed (s:ℝ)⁻¹ (field M A) γ φ)) := by
  let a := (s:ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hm : Measurable (fun σ => (z a : ℝ) • rawMagnetization a σ) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  have hc (f g : RealTest) : Continuous (fun ω : TemperedField => Real.sin (ω f) * ω g) :=
    (Real.continuous_sin.comp (continuous_eval_const f)).mul (continuous_eval_const g)
  rw [affine_cos, pairing, rescaledFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable (hc _ _).aestronglyMeasurable, ← integral_const_mul (factor ν z s)]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  rw [inner_signal ν z hs hφ, inner_direction ν z hs A γ hφ, map_smul]
  simp only [smul_apply, smul_eq_mul]
  ring

end StressTensor.Local.Fourier
end
