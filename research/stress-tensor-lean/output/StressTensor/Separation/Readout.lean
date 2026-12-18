module

public import StressTensor.Separation.OffDiagonal
public import StressTensor.Separation.Spectator
public import StressTensor.RadialAnalytic.Component
public import UniqueCFT.Conformal.Radial.Vacuum
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The vacuum component of the magnetic pair and the conversion of a
bounded two-sphere pairing into an ordinary sphere inner product. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {m : Space μ}

include hμ in
theorem transfer_constant (t : ℝ) : S hcf.1 t (vacuum μ) = vacuum μ := by
  apply ext_inner_left ℝ
  intro x
  rw [← S_symmetric hμ hcf, ← mean_vacuum, ← mean_vacuum]
  exact mean_S hcf.1 _ _

include hμ in
theorem constant_component (x : Space μ) :
    component hcf.1 0 x = ⟪x,vacuum μ⟫ • vacuum μ := by
  have hv : Mode hcf.1 0 (vacuum μ) := by
    intro t ht
    simp [transfer_constant hμ hcf]
  have he := Mode.constant hμ (component_mode hμ hcf 0 x)
  rw [mean_vacuum,component_inner,component_self _ hv] at he
  apply Subtype.ext
  apply Lp.ext
  change (component hcf.1 0 x).val =ᵐ[μ.toMeasure] ⇑(⟪x,vacuum μ⟫ • (vacuum μ).val)
  filter_upwards [he, Lp.coeFn_smul ⟪x,vacuum μ⟫ (vacuum μ).val,
    Lp.coeFn_const 2 μ.toMeasure (1 : ℝ)] with ω h₁ h₂ h₃
  rw [h₁,h₂]
  change _ = _ * Lp.const 2 μ.toMeasure (1:ℝ) ω
  rw [h₃, Function.const_apply, mul_one]

theorem magnetic_component (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    {u : ℂ} (hu : annulus u) :
    component hcf.1 0 (Shear.Element.pair hμ hcf.1 m (planar u)) =
      (‖m‖^2 * ‖u‖^(-2*Δ)) • vacuum μ := by
  rw [constant_component hμ hcf, Shear.Element.pair_vacuum hμ hcf hm hi
    (by rw [planar_radius]; exact hu.1),planar_radius]

def partner (F : Space μ →L[ℝ] Space μ →L[ℝ] ℝ) : Space μ →L[ℝ] Space μ :=
  InnerProductSpace.continuousLinearMapOfBilin F.flip

theorem partner_apply (F : Space μ →L[ℝ] Space μ →L[ℝ] ℝ) (x y : Space μ) :
    ⟪x,partner F y⟫ = F x y := by
  rw [real_inner_comm]
  exact InnerProductSpace.continuousLinearMapOfBilin_apply F.flip y x

def outerState (F : Space μ →L[ℝ] Space μ →L[ℝ] ℝ) (A : Space μ →L[ℝ] Space μ)
    (Z : ℂ → Space μ) (Δ t : ℝ) (v : ℂ) :=
  (t^(2*Δ))⁻¹ • partner (F.comp A) (Z v)

theorem outerState_apply (F : Space μ →L[ℝ] Space μ →L[ℝ] ℝ) (A : Space μ →L[ℝ] Space μ)
    (Z : ℂ → Space μ) (Δ t : ℝ) (v : ℂ) (x : Space μ) :
    ⟪x, outerState F A Z Δ t v⟫ = (t^(2*Δ))⁻¹ * F (A x) (Z v) := by
  rw [outerState, real_inner_smul_right x (partner (F.comp A) (Z v)) (t^(2*Δ))⁻¹, partner_apply]
  rfl

theorem outerState_smooth {Z : ℂ → Space μ} (hz : AnalyticAt ℝ Z 0)
    (F : Space μ →L[ℝ] Space μ →L[ℝ] ℝ) (A : Space μ →L[ℝ] Space μ)
    (Δ t : ℝ) (n : ℕ) : ContDiffAt ℝ n (outerState F A Z Δ t) 0 :=
  (analyticAt_const.fun_smul ((partner (F.comp A)).analyticAt _ |>.fun_comp hz)).contDiffAt

theorem Polar.expansion {V : ℂ → ℂ → ℂ} {H : ℂ → ℂ} {X Y : ℂ → Space μ}
    (h : Polar hμ hcf V H X Y) : Expansion Δ (levels hμ hcf) V H :=
  ⟨h.resolution,h.smooth,h.shifted_smooth⟩

end StressTensor.Separation
end
