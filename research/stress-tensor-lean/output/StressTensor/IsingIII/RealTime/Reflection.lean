module

public import StressTensor.IsingIII.RealTime.Source
public import UniqueCFT.Conformal.Radial.Cubic
public import UniqueCFT.Field.Spectrum.Mirror

/-! Time reflection on the actual cubic exterior record. Component signs
are fixed by the two tensor indices and are canceled by complex conjugation
of the corresponding Wick phase. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.GNS.Spectrum hiding axis
open Matrix Submodule
open scoped ComplexConjugate

def component (i j : Fin 3) : Tensor := Matrix.single i j 1

def sign (i : Fin 3) : ℝ := if i = 0 then -1 else 1

def phase (i j : Fin 3) : ℂ :=
  (-Complex.I) ^ ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) : ℕ)

theorem phase_norm (i j : Fin 3) : ‖phase i j‖ = 1 := by
  simp [phase, norm_pow]

theorem phase_conj (i j : Fin 3) :
    conj (phase i j) = phase i j * ((sign i * sign j : ℝ) : ℂ) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [phase, sign, hi, hj, pow_two]

theorem time_axis (i : Fin 3) :
    (mirror (axis 0)).motion (axis i) = sign i • axis i := by
  funext k
  rw [mirror_axis]
  by_cases h : k = i
  · subst k
    simp [sign]
  simp [axis_other (Ne.symm h)]

theorem time_component (i j : Fin 3) :
    transform (householder (axis 0)) (component i j) = (sign i * sign j) • component i j := by
  have he : component i j = vecMulVec (axis i) (axis j) :=
    Matrix.single_eq_single_vecMulVec_single i j
  rw [he, transform, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
    ← mirror_motion, ← mirror_motion, time_axis, time_axis, smul_vecMulVec,
    vecMulVec_smul, smul_smul]

theorem time_motion (q : Point 2) :
    (mirror (axis 0)).motion q = Wick.timeMirror.motion q := by
  rw [Wick.timeMirror_apply]
  funext i
  rw [mirror_axis]
  by_cases hi : i = 0 <;> simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection, hi]

theorem time_sample (ω : TemperedField) :
    (mirror (axis 0)).sample ω = Wick.timeMirror.sample ω := by
  ext f
  rw [Rigid.sample_apply, Rigid.sample_apply]
  exact congrArg ω (SchwartzMap.ext fun q => by rw [Rigid.pull_apply, Rigid.pull_apply, time_motion])

theorem time_norm (q : Point 2) : ‖(mirror (axis 0)).motion q‖ = ‖q‖ := by
  have hl (x : Point 2) : ‖(mirror (axis 0)).motion x‖ ≤ ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [mirror_axis]
    split <;> simpa only [norm_neg] using norm_le_pi_norm x i
  exact le_antisymm (hl q) (by simpa using hl ((mirror (axis 0)).motion q))

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem time_reflection (F : Ambient μ) :
    Wick.reflectLp hμ F = reflectLp hμ (axis 0) F := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving F (Wick.timeMirror.preserving hμ)).trans ?_
  refine EventuallyEq.trans ?_ (reflectLp_ae hμ (axis 0) F).symm
  exact Eventually.of_forall fun ω => congrArg F (time_sample ω).symm

theorem time_cube (r : ℝ) (F : Ambient μ) :
    reflectLp hμ (axis 0) (Shear.cube r F) = Shear.cube r (reflectLp hμ (axis 0) F) := by
  let V := {x : Point 2 | r < ‖x‖}
  have hm : ∀ z ∈ KernelScale.space μ V, reflectLp hμ (axis 0) z ∈ KernelScale.space μ V := by
    intro z hz
    have he : (mirror (axis 0)).motion ⁻¹' V = V := by
      ext x
      change r < ‖(mirror (axis 0)).motion x‖ ↔ r < ‖x‖
      rw [time_norm]
    have hp := (mirror (axis 0)).sample_local V
    rw [he] at hp
    exact pullback_local ((mirror (axis 0)).preserving hμ) hp hz
  refine (eq_starProjection_of_mem_of_inner_eq_zero
    (hm _ ((KernelScale.space μ V).starProjection_apply_mem F)) ?_).symm
  intro z hz
  rw [← (reflectLp hμ (axis 0)).inner_map_map, map_sub, reflectLp_twice, reflectLp_twice]
  exact starProjection_inner_eq_zero _ _ (hm _ hz)

variable {z : ℝ → NormalizationFactor} {R : WightmanFamily 2} {Δ : ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a} (D : Source h p ha)

theorem Source.reflection (q : Point 2) (r : ℝ) (A : Tensor) :
    Wick.reflectLp ((Probe.full h p).isSubsequentialScalingLimit ha) (D.data.stress q r A) =
      D.data.stress (Wick.timeMirror.motion q) r (transform (householder (axis 0)) A) := by
  rw [time_reflection, Source.data, RadialSpin.data]
  dsimp only
  rw [reflectLp_shift, time_motion, time_cube, D.tensor.mirror, Shear.profile, Shear.profile,
    map_smul, reflectLp_move, reflect_val]

theorem Source.reflect_component {q : Point 2} (hq : q 0 = 0) (r : ℝ) (i j : Fin 3) :
    Wick.reflectLp ((Probe.full h p).isSubsequentialScalingLimit ha)
      (D.data.stress q r (component i j)) =
      (sign i * sign j) • D.data.stress q r (component i j) := by
  have he : Wick.timeMirror.motion q = q := by
    rw [← time_motion]
    funext k
    rw [mirror_axis]
    split
    · subst k
      rw [hq, neg_zero]
    · rfl
  rw [D.reflection, he, time_component, D.stress_smul]

end StressTensor.IsingIII.RealTime
end
