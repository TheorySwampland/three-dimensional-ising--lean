module

public import StressTensor.Mirror.Basis
public import StressTensor.Route.FixedFace
import UniqueCFT.Limit.Unit

/-! Any fixed separation, including either microscopic template, has
the same relative profile on a moving shell. In particular the ratio
of the two exterior norms has a full real-radius limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror.Frame

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c σ ρ B κ δ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {k : Frame} {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}
    (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hn : P.W Native.face ≠ 0)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : 0 < σ * c)
    (hv : Joint.MagneticFamily ν p μ z V)
    (hf : IsFullScalingLimit ν p μ) (hsign : σ = 1 ∨ σ = -1)
    (hl : ProfileLine (LocalCharacter hμ k) δ (k.vector P)) (hpar : Admissible B κ δ)

include hn hfu hc hv hf hsign hl hpar

theorem fixed_growth (f : ℕ) :
    Growth (magnitude ν (k.supported f)) B (threshold B κ) := by
  have hc' : c ≠ 0 := right_ne_zero_of_mul (ne_of_gt hc)
  obtain ⟨n, hn', hg⟩ := growing hf hv hn hl hpar hfu hc'
  obtain ⟨K, hk, hp⟩ := correlation_lower hcf hn hfu hc hv hf hsign hl hpar hg
  cases k
  · exact Route.growth_fixed_face hpar.one_lt hpar.threshold_pos hn' hg hk hp f
  exact Route.growth_fixed hpar.one_lt hpar.threshold_pos hg hk hp f

theorem fixed_moving (f : ℕ) (r : Realization ν p a μ) {o : ℕ → Site} {x : Point 2}
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x)) (hr : 0 < ρ) :
    Tendsto (fun j => (magnitude ν (k.supported f) (1 / a j))⁻¹ •
      Kernel.forecast r o ρ j (Kernel.lift r j (reading ν ((k.supported f).shift (o j)))))
      atTop (𝓝 (bulkMap μ ((σ / ‖k.vector P 1‖) • shiftLp hμ x (k.vector P ρ)))) :=
  moving hcf hn hfu hc r hv hf hsign hl hpar
    (fixed_growth hcf hn hfu hc hv hf hsign hl hpar f) ho hr

theorem fixed_ratio (f : ℕ) (hr : 0 < ρ) :
    Tendsto (fun R : ℝ => magnitude ν (k.supported f) (ρ * R) /
      magnitude ν (k.supported f) R) atTop (𝓝 (‖k.vector P ρ‖ / ‖k.vector P 1‖)) := by
  have hg := fixed_growth hcf hn hfu hc hv hf hsign hl hpar f
  have ht : Tendsto (fun t : ℝ => magnitude ν (k.supported f) (ρ * t⁻¹) /
      magnitude ν (k.supported f) t⁻¹) (𝓝[>] 0) (𝓝 (‖k.vector P ρ‖ / ‖k.vector P 1‖)) := by
    apply UniqueCFT.tendsto_of_vanishing_mesh
    intro a ha
    apply tendsto_of_subseq_tendsto
    intro s hs
    have hm : IsVanishingMesh (a ∘ s) := ⟨fun _ => ha.1 _, ha.2.comp hs⟩
    obtain ⟨t, _, ⟨r⟩⟩ := exists_realization (ν := ν) (hf.isSubsequentialScalingLimit hm)
    have hu := (centered hcf hn hfu hc r hv hf hsign hl hpar hg hr).norm
    have hs' : |σ| = 1 := by rcases hsign with rfl | rfl <;> norm_num
    rw [LinearIsometry.norm_map, norm_smul, Real.norm_eq_abs, abs_div, hs',
      abs_of_nonneg (norm_nonneg _), one_div, inv_mul_eq_div] at hu
    refine ⟨t, hu.congr fun n => ?_⟩
    simp only [relative, norm_smul, Real.norm_eq_abs, magnitude, abs_inv,
      abs_of_nonneg (norm_nonneg _), one_mul, LinearIsometry.norm_map, inv_mul_eq_div,
      Function.comp_apply, div_eq_mul_inv]
  simpa only [Function.comp_def, inv_inv] using ht.comp tendsto_inv_atTop_nhdsGT_zero

end StressTensor.Mirror.Frame
end
