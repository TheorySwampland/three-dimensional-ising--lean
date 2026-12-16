module

public import UniqueCFT.Conformal.Spectrum.Physical
public import UniqueCFT.Conformal.Diamond.Profile
public import UniqueCFT.Field.GNS.Derivative
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! Recover the real-time magnetic dilation law from the heated point.
Both sides are first smeared in all three coordinates while the heat
parameter is positive. Taking its strong boundary value requires no
intertwining statement for an unbounded operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter MeasureTheory Geometry.Wedge GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open Diamond (scaleTest pushScale integral_pushScale)
open scoped Topology

/-- The vacuum vectors with a positive imaginary-time displacement
are the translation orbit of a single heated point, smeared against
ordinary spacetime tests. -/
def HeatedPoint (R : WightmanFamily 2) (ψ : ℝ → GNS.space R) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    (timeHeat R).T r (GNS.one R f) = ∫ x, f x • GNS.translation R x (ψ r)

variable {R : WightmanFamily 2} {ψ : ℝ → GNS.space R} {Δ : ℝ}
    {V : ℝ → Motion (GNS.space R)}

theorem compact_scaleTest (Δ s : ℝ) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (scaleTest Δ s f : Point 2 → ℝ) := by
  have he := Real.exp_pos s
  refine (hf.comp_smul (inv_pos.mpr he).ne').mono' ?_
  intro x hx
  by_contra hn
  apply hx
  rw [scaleTest, smul_apply, Diamond.pushScale_apply he,
    image_eq_zero_of_notMem_tsupport hn, mul_zero, smul_zero]

namespace HeatedPoint

variable (P : HeatedPoint R ψ)
    (hV : ∀ (s : ℝ) (x : Point 2) (ξ : GNS.space R),
      V s (GNS.translation R x ξ) = GNS.translation R (Real.exp s • x) (V s ξ))
    (hψ : ∀ r : ℝ, 0 < r → ∀ s : ℝ, V s (ψ r) = Real.exp (s * Δ) • ψ (Real.exp s * r))

include P hV hψ

theorem scale_heat (s : ℝ) (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ))
    {r : ℝ} (hr : 0 < r) :
    V s ((timeHeat R).T r (GNS.one R f)) =
      (timeHeat R).T (Real.exp s * r) (GNS.one R (scaleTest Δ s f)) := by
  rw [P _ hr f hf, P _ (mul_pos (Real.exp_pos s) hr) _ (compact_scaleTest Δ s hf)]
  simp only [scaleTest, smul_apply, smul_eq_mul, mul_smul, integral_smul,
    integral_pushScale (Real.exp_pos s)]
  refine ((V s).toLinearIsometry.integral_comp_comm _).symm.trans ?_
  rw [← integral_smul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change V s (f x • GNS.translation R x (ψ r)) = _
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul, hV, hψ _ hr,
    ← Complex.coe_smul (Real.exp (s * Δ)), map_smul, Complex.coe_smul, smul_comm]

theorem scale_one (s : ℝ) (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    V s (GNS.one R f) = GNS.one R (scaleTest Δ s f) := by
  have ht : Tendsto (fun r : ℝ => Real.exp s * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hl : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hl.const_mul (Real.exp s)
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mul_pos (Real.exp_pos s) hr
  have h₁ := ((V s).continuous.tendsto _).comp (timeHeat_tendsto R (GNS.one R f))
  have h₂ := (timeHeat_tendsto R (GNS.one R (scaleTest Δ s f))).comp ht
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact P.scale_heat hV hψ s f hf hr

end HeatedPoint
end UniqueCFT.Magnetic
end
