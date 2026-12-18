module

public import StressTensor.Mirror.Puncture
public import StressTensor.Shear.Matrix.Single
public import StressTensor.Shear.Matrix.Continuous
public import StressTensor.RadialAnalytic.Interior

/-! One moving insertion is real analytic off the fixed centers. The
same holds for its four reflected terms after removing only a finite
set disjoint from the original chamber window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Separation
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x y m : Space μ}

theorem one_analytic (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hm : Mode hcf.1 Δ m) : Puncture.One (Shear.Element.matrix hμ hcf.1 x y m) := by
  intro l z hz hz'
  obtain ⟨b, hb, H, he⟩ := Shear.Element.single hμ hcf hx hy hm l hz hz'
  have h := (H.analyticAt _).fun_comp ((analyticAt_const (v := (b^Δ)⁻¹)).fun_smul
    (RadialAnalytic.fieldAt_offset hμ hcf hm z b))
  have hr : ContinuousAt (fun u : Point 2 => radius (u-z)) z :=
    Shear.Element.radius_continuous.continuousAt.comp
      (continuousAt_id.sub continuousAt_const)
  apply h.congr
  filter_upwards [hr.eventually_lt_const (by simpa [radius_is_norm] using hb :
    radius (z-z) < b)] with u hu
  have hv := he (u-z) hu
  rw [add_sub_cancel] at hv
  exact hv.symm

theorem analytic (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hm : Mode hcf.1 Δ m) {l : List (Point 2)} {D : Set (Point 2)}
    (hw : Window D) (ha : ∀ u ∈ D, ∀ p ∈ l, Apart u p) :
    ∀ i : Fin 4, i ≠ 0 → ∀ z ∈ D,
      Extends D (single (fun v => Shear.Element.matrix hμ hcf.1 x y m (l ++ v)) i z) :=
  fun _ hi _ hz => Puncture.extends_single
    (Shear.Element.symmetric hμ hcf.1 x y m) (one_analytic hμ hcf hx hy hm) hw ha hi hz

end StressTensor.Mirror
end
