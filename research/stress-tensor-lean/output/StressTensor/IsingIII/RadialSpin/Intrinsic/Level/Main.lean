module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! Strong convergence of a shrinking cubic window on the real sphere.
Scalar convergence on a separating family suffices because
a surviving lower level would give a nonzero vector invisible to all
those readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

private theorem radial_time : Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private theorem cubic_weight {r : ℝ} (hr : 0 < r) :
    Real.exp (3 * -Real.log r) = (r ^ 3)⁻¹ := by
  rw [mul_neg, Real.exp_neg, ← Real.exp_log (pow_pos hr 3), Real.log_pow]
  norm_num

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {ι : Type*} (V : ι → Space μ)
    (hV : ∀ y : Space μ, (∀ i, ⟪V i, y⟫ = 0) → y = 0)
    (x : Space μ) (hb : ∀ i, ∃ b : ℝ,
      Tendsto (fun r : ℝ => ⟪V i, (r ^ 3)⁻¹ • S hcf.1 (-Real.log r) x⟫) (𝓝[>] 0) (𝓝 b))

include hμ hV hb

/-- No radial component strictly below energy three can survive. -/
theorem lower_zero (d : ℝ) (hd : d < 3) : component hcf.1 d x = 0 := by
  by_contra hn
  obtain ⟨e, he, hne, hlim⟩ := Pseudo.leading_below hμ hcf ⟨d, hd, hn⟩
  apply hne
  apply hV
  intro i
  obtain ⟨b, hi⟩ := hb i
  have hz := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (radial_time.const_mul_atTop (sub_pos.mpr he))).mul hi
  rw [zero_mul] at hz
  have hc := (tendsto_const_nhds (x := V i)).inner (𝕜 := ℝ) (hlim.comp radial_time)
  refine tendsto_nhds_unique_of_eventuallyEq hc hz ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hv : Real.exp (e * -Real.log r) • S hcf.1 (-Real.log r) x =
      Real.exp (-((3 - e) * -Real.log r)) • ((r ^ 3)⁻¹ • S hcf.1 (-Real.log r) x) := by
    rw [← cubic_weight hr, smul_smul, ← Real.exp_add,
      show -((3 - e) * -Real.log r) + 3 * -Real.log r = e * -Real.log r by ring]
  simp only [Function.comp_apply, hv]
  exact real_inner_smul_right (V i) ((r ^ 3)⁻¹ • S hcf.1 (-Real.log r) x)
    (Real.exp (-((3 - e) * -Real.log r)))

/-- The cubic rescaling converges in the Hilbert norm to the energy-three
projection, even if that projection vanishes. -/
theorem strong_limit :
    Tendsto (fun r : ℝ => (r ^ 3)⁻¹ • S hcf.1 (-Real.log r) x)
      (𝓝[>] 0) (𝓝 (component hcf.1 3 x)) := by
  refine ((Pseudo.scaled_limit hμ hcf (lower_zero hμ hcf V hV x hb)).comp radial_time).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Function.comp_apply, cubic_weight hr]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
