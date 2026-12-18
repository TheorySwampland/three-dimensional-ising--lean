module

public import StressTensor.Shear.Matrix.Scale
public import StressTensor.Separation.Plane
import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Tactic.FinCases

/-! The four reflected placements of one planar pair. All of the
operators are isometries, commute with radial transfer, and preserve
the vacuum, including when the first reflecting normal vanishes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Separation

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ) {m : Space μ}

def normal₀ (g : Fin 4) : Point 2 := if g = 1 ∨ g = 3 then axis 0 else 0

def normal₁ (g : Fin 4) : Point 2 := if g = 2 ∨ g = 3 then axis 1 else 0

theorem act_motion (g : Fin 4) (z : Point 2) :
    (mirror (normal₁ g)).motion ((mirror (normal₀ g)).motion z) = act g z := by
  funext i
  fin_cases g <;> fin_cases i <;> norm_num [normal₀, normal₁, mirror_axis, act]

theorem act_radius (g : Fin 4) (v : Point 2) : radius (act g v) = radius v := by
  rw [← act_motion, mirror_radius, mirror_radius]

def orient (g : Fin 4) (w : Point 2) : Space μ →L[ℝ] Space μ :=
  (reflect hμ (normal₁ g)).toContinuousLinearMap.comp
    ((reflect hμ (normal₀ g)).toContinuousLinearMap.comp
      (reflect hμ w).toContinuousLinearMap)

theorem orient_apply (g : Fin 4) (w : Point 2) (v : Space μ) :
    orient hμ g w v = reflect hμ (normal₁ g) (reflect hμ (normal₀ g) (reflect hμ w v)) := rfl

theorem orient_norm (g : Fin 4) (w : Point 2) (v : Space μ) : ‖orient hμ g w v‖ = ‖v‖ := by
  rw [orient_apply, LinearIsometry.norm_map, LinearIsometry.norm_map, LinearIsometry.norm_map]

theorem orient_pair (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (g : Fin 4) (w : Point 2) (u : ℂ) :
    orient hμ g w (Shear.Element.pair hμ hcf.1 m (planar u)) =
      Shear.Element.pair hμ hcf.1 m (act g (plane w u)) := by
  rw [orient_apply, Shear.Element.pair_reflect hμ hcf.1 hm hi,
    Shear.Element.pair_reflect hμ hcf.1 hm hi,
    Shear.Element.pair_reflect hμ hcf.1 hm hi, act_motion]
  rfl

theorem orient_S (g : Fin 4) (w : Point 2) (t : ℝ) (v : Space μ) :
    orient hμ g w (S hs t v) = S hs t (orient hμ g w v) := by
  rw [orient_apply, reflect_S, reflect_S, reflect_S, orient_apply]

theorem reflect_vacuum (v : Point 2) : reflect hμ v (vacuum μ) = vacuum μ := by
  apply Subtype.ext
  rw [reflect_val]
  apply Lp.ext
  have hv : (vacuum μ).val =ᵐ[μ.toMeasure] fun _ => (1:ℝ) :=
    Lp.coeFn_const 2 μ.toMeasure (1:ℝ)
  exact ((reflectLp_ae hμ v _).trans
    (((mirror v).preserving hμ).quasiMeasurePreserving.ae_eq_comp hv)).trans hv.symm

theorem orient_vacuum (g : Fin 4) (w : Point 2) :
    orient hμ g w (vacuum μ) = vacuum μ := by
  rw [orient_apply, reflect_vacuum, reflect_vacuum, reflect_vacuum]

end StressTensor.Mirror
end
