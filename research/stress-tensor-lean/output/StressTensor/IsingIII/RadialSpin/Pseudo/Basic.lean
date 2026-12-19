module

public import StressTensor.Cone.Character
public import StressTensor.Cone.Source
public import StressTensor.Shear.Line

/-! The two odd coordinate mirrors and magnetic spin reversal specify
the character before imposing any condition on the remaining mirror
or on exchange of the first two axes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

/-- No parity is prescribed for the third mirror or the axis exchange. -/
structure Wide (x : Space μ) : Prop where
  even : UniqueCFT.Radial.Even hμ x
  first : reflect hμ (axis 0) x = -x
  second : reflect hμ (axis 1) x = -x

def Third (x : Space μ) : Prop := Wide hμ x ∧ Mode hcf.1 3 x

/-- Test positivity directly against exterior words at the third level. -/
def sectionCone (r : Realization ν p b μ) : Set (Space μ) :=
  {x | Third hμ hcf x ∧ Cone.Positive r Δ x.val}

/-- The projection property needed for inserting an annular weight. -/
def Projects (r : Realization ν p b μ) : Prop :=
  ∀ x : Space μ, Wide hμ x → Cone.Positive r Δ x.val →
    component hcf.1 3 x ∈ sectionCone hμ hcf r

variable {hμ hcf} {x y : Space μ} {z : Ambient μ} {J : TemperedField → ℝ}

theorem Wide.character (hx : Wide hμ x) : Cone.Character hμ x.val :=
  ⟨congrArg Subtype.val hx.even, congrArg Subtype.val hx.first, congrArg Subtype.val hx.second⟩

theorem of_character (hz : Cone.Character hμ z) (hs : IsScaleCovariant μ Δ) :
    Wide hμ (shell hs 1 z) := by
  constructor
  · rw [UniqueCFT.Radial.Even, Shear.shell_spin, hz.even]
  · rw [Shear.shell_reflect, hz.first, map_neg]
  · rw [Shear.shell_reflect, hz.second, map_neg]

theorem Wide.at_level (hx : Wide hμ x) (hcf : IsConformalField μ Δ) (d : ℝ) :
    Wide hμ (component hcf.1 d x) := by
  constructor
  · rw [UniqueCFT.Radial.Even, Shear.component_spin hμ hcf, show spin hμ x = x from hx.even]
  · rw [Shear.component_reflect hμ hcf, hx.first, map_neg]
  · rw [Shear.component_reflect hμ hcf, hx.second, map_neg]

theorem Wide.third (hx : Wide hμ x) (hcf : IsConformalField μ Δ) :
    Third hμ hcf (component hcf.1 3 x) :=
  ⟨hx.at_level hcf 3, component_mode hμ hcf 3 x⟩

theorem third_product (hy : Third hμ hcf y) (hJ : MemLp J 2 μ.toMeasure) :
    MemLp (fun ω => J ω * y.val ω) 2 μ.toMeasure := by
  obtain ⟨C, _, hC⟩ := mode_bound hμ hcf.1 3
  refine hJ.of_le_mul (hJ.aestronglyMeasurable.mul (Lp.memLp y.val).aestronglyMeasurable)
    (c := C * ‖y‖) ?_
  filter_upwards [hC _ hy.2] with ω hw
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by rwa [Real.norm_eq_abs]) (norm_nonneg _)

end StressTensor.IsingIII.RadialSpin.Pseudo
end
