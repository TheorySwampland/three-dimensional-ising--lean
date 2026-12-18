module

public import StressTensor.Lower.Radial.Exterior
public import StressTensor.Lower.Probe
public import StressTensor.Mollifier.Basic
public import StressTensor.Bump.Main
import UniqueCFT.Analysis.HarmonicProfile

/-! Roll the affine response on a single radial window into a smoothed
stress test. Only the separated response to two magnetic probes is needed
for detection. The field unit and the factor of the radius are explicit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Radial UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ ρ c : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (U : Extraction.Window hμ)
    (V : Point 2 → ℝ → Ambient μ) {H : Point 2 → Tensor} {f : Fin 2 → RealTest}
    {S : Ward.Reading}

/-- The radial experiment before the microscopic shear units are fixed.
Only a common small-radius range on a fixed separated test is required. -/
def Coarse (S : Ward.Reading) (c : ℝ) : Prop :=
  ∀ (f : Fin 2 → RealTest) (H : Point 2 → Tensor) (ρ : ℝ), IsCompactFamily f →
    IsTensorTest H → 0 < ρ → Clear H f ρ →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport H,
      S 2 (Mollifier.window (Bump.φ r) H x) f =
        c^2 * sample hμ (shrink hcf U r) H ((Magnetic.of_tangent hμ hcf).vector (f 0) (f 1)) x

/-- An exterior identity for each translated bump implies the common
small-radius identity used under the integral. -/
theorem coarse_of_bump
    (hh : ∀ (f : Fin 2 → RealTest), IsCompactFamily f →
      ∀ (r : ℝ), 0 < r → ∀ (x : Point 2), (∀ i, ∀ y ∈ tsupport ⇑(f i), r < radius (y-x)) →
      ∀ A : Tensor, A.IsSymm →
        S 2 (fun y => Bump.centered r x y • A) f =
          c^2 * ⟪shiftLp hμ x ((r^3)⁻¹ • move hcf.1 (-Real.log r) (U.ambient A)),
            (Magnetic.of_tangent hμ hcf).vector (f 0) (f 1)⟫) :
    Coarse hcf U S c := by
  intro f H ρ hf hH hρ hc
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)]
    with r hr hr' x hx
  have he (i : Fin 2) (y : Point 2) (hy : y ∈ tsupport ⇑(f i)) : r < radius (y-x) :=
    (show r < ρ from hr').trans ((hc x hx i y hy).trans_le
      (UniqueCFT.norm_le_euclidean_radius _))
  change S 2 (fun y => Bump.φ r (y-x) • H x) f = _
  simpa only [Bump.centered_apply,sample,shrink_apply] using
    hh f hf r hr x he (H x) (hH.2.1 x)

/-- Approximation and exchange combined, on the given separated test. -/
def Resolves (S : Ward.Reading) : Prop :=
  ∀ (f : Fin 2 → RealTest) (H : Point 2 → Tensor) (ρ : ℝ), IsCompactFamily f →
    IsTensorTest H → 0 < ρ → Clear H f ρ →
      Tendsto (fun r => ∫ x, S 2 (Mollifier.window (Bump.φ r) H x) f)
        (𝓝[>] 0) (𝓝 (S 2 H f))

private theorem zero_window (hlin : Ward.IsLinearReading S)
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (r : ℝ) (x : Point 2)
    (hx : x ∉ tsupport H) : S 2 (Mollifier.window (Bump.φ r) H x) f = 0 := by
  have hz : Mollifier.window (Bump.φ r) H x = fun y => H y - (1 : ℝ) • H y := by
    funext y
    rw [Mollifier.window,image_eq_zero_of_notMem_tsupport hx,smul_zero,one_smul,sub_self]
  rw [hz,hlin _ _ hf _ _ hH hH,one_mul,sub_self]

theorem represents_at (hlin : Ward.IsLinearReading S) (hr : Resolves S)
    (hw : Coarse hcf U S c) (hp : 0 < c)
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (hρ : 0 < ρ) (hc : Clear H f ρ) :
    c⁻¹ ^ 2 * S 2 H f =
      ∫ x, ∫ φ, ((U.response hcf).data V).stress x ρ (H x) φ * (∏ i, φ (f i)) ∂μ.toMeasure := by
  let hm := Magnetic.of_tangent hμ hcf
  have hl := (exterior hcf U V hm hf hH hρ hc).const_mul (c^2)
  have he : S 2 H f = c^2 *
      ∫ x, ∫ φ, ((U.response hcf).data V).stress x ρ (H x) φ * (∏ i, φ (f i)) ∂μ.toMeasure := by
    apply tendsto_nhds_unique (hr f H ρ hf hH hρ hc)
    refine hl.congr' ?_
    filter_upwards [hw f H ρ hf hH hρ hc] with r hh
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport H
    · exact (hh x hx).symm
    simp only [zero_window hlin hf hH r x hx,sample,image_eq_zero_of_notMem_tsupport hx,
      map_zero,inner_zero_left,mul_zero]
  rw [he, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hp.ne')]

theorem represents (hlin : Ward.IsLinearReading S) (hr : Resolves S)
    (hw : Coarse hcf U S c) (hp : 0 < c) :
    Represents ((U.response hcf).data V).stress S c :=
  fun _ _ _ hf hH hρ hc => represents_at hcf U V hlin hr hw hp hf hH hρ
    (fun x hx i y hy => lt_trans (by linarith only [hρ]) (hc x hx i y hy))

theorem reads (hlin : Ward.IsLinearReading S) (hr : Resolves S)
    (hw : Coarse hcf U S c) (hp : 0 < c) (he : η = μ.map (fun φ => c • φ))
    (ht : Ward.IsTranslation η S) :
    Reads ((U.response hcf).data V).stress :=
  reads_of_translation hp he (represents hcf U V hlin hr hw hp) ht

end StressTensor.Lower.Radial
end
