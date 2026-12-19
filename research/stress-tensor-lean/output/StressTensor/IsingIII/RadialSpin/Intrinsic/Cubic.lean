module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Coordinates
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Level.Main

/-! Exact cubic contraction on the actual complex radial space.
The strict spectral remainder is used on each real coordinate before
passing back to a strong limit on the complex Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

/-- Radial scaling on an insertion of dimension three. -/
def cubic (x : Sphere μ) (r : ℝ) : Sphere μ :=
  extend ((r^3)⁻¹ • S hs (-Real.log r)) x

include hμ in
theorem cubic_pair (v : Space μ) (x : Sphere μ) (r : ℝ) :
    ⟪embed v, cubic hcf.1 x r⟫_ℂ =
      (((r ^ 3)⁻¹ : ℝ) : ℂ) * ⟪embed (S hcf.1 (-Real.log r) v), x⟫_ℂ := by
  rw [embed_pair, embed_pair, cubic, re_extend, im_extend, smul_apply,
    smul_apply, real_inner_smul_right, real_inner_smul_right,
    S_symmetric hμ hcf, S_symmetric hμ hcf, Complex.ofReal_mul, Complex.ofReal_mul,
    mul_add, mul_left_comm _ Complex.I]

variable {ι : Type*} (V : ι → Space μ)
    (hV : ∀ x : Space μ, (∀ i, ⟪V i, x⟫_ℝ = 0) → x = 0)
    (x : Sphere μ)
    (hb : ∀ i, ∃ b : ℂ, Tendsto (fun r : ℝ => ⟪embed (V i), cubic hcf.1 x r⟫_ℂ)
      (𝓝[>] 0) (𝓝 b))

include hb in
private theorem real_tests (i : ι) : ∃ b : ℝ,
    Tendsto (fun r : ℝ => ⟪V i, (r^3)⁻¹ • S hcf.1 (-Real.log r) (re x)⟫_ℝ)
      (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨b, hi⟩ := hb i
  refine ⟨b.re, ?_⟩
  simpa only [Function.comp_def, embed_pair_re, cubic, re_extend, smul_apply]
    using (Complex.continuous_re.tendsto b).comp hi

include hb in
private theorem imaginary_tests (i : ι) : ∃ b : ℝ,
    Tendsto (fun r : ℝ => ⟪V i, (r^3)⁻¹ • S hcf.1 (-Real.log r) (im x)⟫_ℝ)
      (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨b, hi⟩ := hb i
  refine ⟨b.im, ?_⟩
  simpa only [Function.comp_def, embed_pair_im, cubic, im_extend, smul_apply]
    using (Complex.continuous_im.tendsto b).comp hi

include hμ hV hb

theorem cubic_lower (d : ℝ) (hd : d < 3) : extend (component hcf.1 d) x = 0 := by
  have hr := lower_zero hμ hcf V hV (re x) (real_tests hcf V x hb) d hd
  have hi := lower_zero hμ hcf V hV (im x) (imaginary_tests hcf V x hb) d hd
  rw [extend, hr, hi, map_zero, smul_zero, add_zero]

theorem cubic_limit :
    Tendsto (cubic hcf.1 x) (𝓝[>] 0) (𝓝 (extend (component hcf.1 3) x)) := by
  have hr := strong_limit hμ hcf V hV (re x) (real_tests hcf V x hb)
  have hi := strong_limit hμ hcf V hV (im x) (imaginary_tests hcf V x hb)
  have h₁ := (embed.continuous.tendsto _).comp hr
  have h₂ := (embed.continuous.tendsto _).comp hi
  exact h₁.add (tendsto_const_nhds.smul h₂)

omit hV hb in
theorem projected_energy (d : ℝ) : Energy hcf.1 d (extend (component hcf.1 d) x) := by
  rw [Energy, re_extend, im_extend]
  exact ⟨component_mode hμ hcf d _, component_mode hμ hcf d _⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
