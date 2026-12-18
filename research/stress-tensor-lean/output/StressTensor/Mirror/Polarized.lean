module

public import StressTensor.Mirror.Scale

/-! Both signed calibrations are eventually nonzero. Each of the two
distinguished polarizations converges strongly on every moving shell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror.Frame

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c σ B κ δ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {k : Frame} {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}
    (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hn : P.W Native.face ≠ 0)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : 0 < σ * c)
    (hv : Joint.MagneticFamily ν p μ z V)
    (hf : IsFullScalingLimit ν p μ) (hsign : σ = 1 ∨ σ = -1)
    (hl : ProfileLine (LocalCharacter hμ k) δ (k.vector P)) (hpar : Admissible B κ δ)

private theorem product_eq {u d τ : ℝ} (ht : τ = 1 ∨ τ = -1) (hu : 0 < u) :
    τ*u*d*(τ/u) = d := by
  rcases ht with rfl | rfl <;> field_simp

include hn hfu hc hv hf hsign hl hpar

theorem scale_ne_zero : ∀ᶠ R : ℝ in atTop, k.scale P σ R ≠ 0 := by
  have hg := nearest hcf hn hfu hc hv hf hsign hl hpar
  have hpos := retained hf hcf.1 hl.line hpar (k.supported 0) (k.character 0) hg
  have hs : σ ≠ 0 := left_ne_zero_of_mul (ne_of_gt hc)
  have hd : k.multiplier P σ ≠ 0 := mul_ne_zero
    (mul_ne_zero hs (hl.positive one_pos).ne')
    (mul_ne_zero k.weight_pos.ne' (norm_ne_zero_iff.mpr hn))
  filter_upwards [hpos, eventually_gt_atTop (0:ℝ)] with R hr hp
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_pos hp 3).ne' hr.1.ne')) hd

theorem polarization :
    KernelScale.AtPolarization ν p μ (scales P σ) k.matrix
      (fun x ρ => (P.data V).stress x ρ k.matrix) := by
  intro a r x o ho ρ hr
  have hg := nearest hcf hn hfu hc hv hf hsign hl hpar
  have hm := moving hcf hn hfu hc r hv hf hsign hl hpar hg ho hr
  have ht := hm.const_smul (k.multiplier P σ)
  rw [← map_smul, smul_smul, multiplier, product_eq hsign (hl.positive one_pos)] at ht
  dsimp only
  rw [P.stress_shift, k.matrix_image P V hn, map_smul]
  exact ht.congr fun j => (pull_scale k P σ r o ρ j (k.amount_scales P σ (a j)⁻¹)).symm

end StressTensor.Mirror.Frame
end
