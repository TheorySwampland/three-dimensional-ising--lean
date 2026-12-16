module

public import UniqueCFT.Conformal.Transfer.HeatProxy
public import UniqueCFT.Lattice.Transfer.Centering
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-scale heat comparison from the signed determinant

The coefficient is chosen against the fixed real exterior reading j.
It is independent of the heat time, the exterior vector and the local
representative selected for the centered insertion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Entropy.Kosaki Signed Coupling
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum GNS.Spectrum.Wick StripWindow.Interior
open scoped InnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    {z : ℂ} {h d t C D : ℝ} {w : Lp ℂ 2 μ.toMeasure}
    {g j : Lp ℝ 2 μ.toMeasure} {A B : GNS.space R}

def heatCoefficient (B : GNS.space R) (g j : Lp ℝ 2 μ.toMeasure) : ℂ :=
  probeRatio (identification hμ hR B).val g j

theorem heatCoefficient_real (B : GNS.space R) (g j : Lp ℝ 2 μ.toMeasure)
    (hb : complexVector (realPart (identification hμ hR B).val) =
      (identification hμ hR B).val) :
    heatCoefficient hμ hR B g j =
      Complex.ofReal (⟪j,realPart (identification hμ hR B).val⟫_ℝ / ⟪g,j⟫_ℝ) := by
  rw [heatCoefficient, probeRatio, ← hb, complexVector_inner, Complex.ofReal_div]
  rw [hb]

theorem norm_le_of_elements {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : E} {M : ℝ} (hm : 0 ≤ M) (h : ∀ y, ‖⟪y,x⟫_ℂ‖ ≤ M * ‖y‖) : ‖x‖ ≤ M := by
  by_cases hx : x = 0
  · simpa only [hx, norm_zero] using hm
  have he := h x
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq] at he
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr hx)

theorem heat_ratio_matrix (hh : 0 < h) (hd : h ≤ d) (ht : 7*d < t)
    (he : Estimate μ.toMeasure (localField (proxyBall z h)) (localField (farAbove z d)) C D)
    (hD : 0 ≤ D) (hw : Represents μ z h (identification hμ hR B).val w)
    (hB : ⟪GNS.vacuum R,B⟫_ℂ = 0)
    (hA : (identification hμ hR A).val = complexVector g)
    (hg : g ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure)
    (hj : j ∈ lpMeas ℝ ℝ (localField (farAbove z d)) 2 μ.toMeasure)
    (hg₀ : (∫ ω, g ω ∂μ.toMeasure) = 0) (hp : 0 < ⟪g,j⟫_ℝ) (x : GNS.space R) :
    ‖⟪x,(timeHeat R).T t B - heatCoefficient hμ hR B g j • (timeHeat R).T t A⟫_ℂ‖ ≤
      (4 * D * ‖w‖ * ‖g‖ * ‖j‖ / ⟪g,j⟫_ℝ) * ‖x‖ := by
  have hw₀ : (∫ ω, w ω ∂μ.toMeasure) = 0 := by
    rw [hw.integral, ← identification_vacuum hμ hR]
    exact ((identification hμ hR).inner_map_map _ _).trans hB
  have hd' := hh.trans_le hd
  have ht' : 0 ≤ t := (by positivity : 0 ≤ 7*d).trans ht.le
  have hy := receiving_far hμ z hR hd' ht x
  have hb := he.vector_ratio hw.local_mem hg hy hj hw₀ hg₀ hp hD
  rw [inner_sub_right, inner_smul_right, inner_heat hμ hR ht', inner_heat hμ hR ht',
    hA, heatCoefficient, probeRatio, ← hw.far hd hy, ← hw.far hd (complexVector_mem hj)]
  refine hb.trans_eq ?_
  rw [receiving_norm]
  ring

theorem heat_ratio (hh : 0 < h) (hd : h ≤ d) (ht : 7*d < t)
    (he : Estimate μ.toMeasure (localField (proxyBall z h)) (localField (farAbove z d)) C D)
    (hD : 0 ≤ D) (hw : Represents μ z h (identification hμ hR B).val w)
    (hB : ⟪GNS.vacuum R,B⟫_ℂ = 0)
    (hA : (identification hμ hR A).val = complexVector g)
    (hg : g ∈ lpMeas ℝ ℝ (localField (proxyBall z h)) 2 μ.toMeasure)
    (hj : j ∈ lpMeas ℝ ℝ (localField (farAbove z d)) 2 μ.toMeasure)
    (hg₀ : (∫ ω, g ω ∂μ.toMeasure) = 0) (hp : 0 < ⟪g,j⟫_ℝ) :
    ‖(timeHeat R).T t B - heatCoefficient hμ hR B g j • (timeHeat R).T t A‖ ≤
      4 * D * ‖w‖ * ‖g‖ * ‖j‖ / ⟪g,j⟫_ℝ :=
  norm_le_of_elements (by positivity)
    (heat_ratio_matrix hμ hR hh hd ht he hD hw hB hA hg hj hg₀ hp)

end UniqueCFT.Transfer
end
