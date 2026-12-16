module

public import UniqueCFT.Field.ReflectionGram
public import UniqueCFT.Field.RadialBasic
public import UniqueCFT.Field.ReflectionOrder

/-! Reflection positivity in time and the two transverse coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

private theorem reflected_radius (s t : ℝ) (z w : ℂ) :
    radius ((![t, w.re, w.im] : Point 2) - timeReflection 2 ![s, z.re, z.im]) =
      Real.sqrt ((s + t) ^ 2 + ‖z - w‖ ^ 2) := by
  unfold radius
  apply congrArg Real.sqrt
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp [Fin.sum_univ_three, timeReflection]
  ring

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- Any normalized subsequential field has a reflection-positive radial
two-point kernel in the whole half-space. -/
theorem radial_rp (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) : RadialRP (radial K) := by
  intro n t z c ht
  let x (i : Fin n) : Point 2 := ![t i, (z i).re, (z i).im]
  have h (i j : Fin n) :
      K 2 ![timeReflection 2 (x i), x j] =
        radial K (Real.sqrt ((t i + t j) ^ 2 + ‖z i - z j‖ ^ 2)) := by
    have hne : timeReflection 2 (x i) ≠ x j := by
      intro he
      have he' : -t i = t j := congrFun he 0
      linarith only [ht i, ht j, he']
    rw [radial_pair hμ hK hne]
    exact congrArg (radial K) (reflected_radius _ _ _ _)
  simpa only [h] using reflected_points_nonneg hμ hK x c ht

/-- Continuum proof of monotonicity by reflection in the half-space. -/
theorem radial_antitone (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) : AntitoneOn (radial K) (Set.Ioi 0) :=
  (radial_rp hμ hK).antitone

end UniqueCFT
end
