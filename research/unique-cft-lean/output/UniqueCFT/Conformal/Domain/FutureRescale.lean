module

public import UniqueCFT.Conformal.Domain.FutureCentered

/-! On a scale-covariant reconstruction, the completed family of
centered diamonds meets every localization and dilation hypothesis
of the magnetic common-domain criterion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum
open UniqueCFT.Geometry

theorem future_smul_pos {x : Point 2} {u : ℝ} (hu : 0 < u)
    (hx : x ∈ openFutureCone 2) : u • x ∈ openFutureCone 2 := by
  refine ⟨mul_pos hu hx.1,?_⟩
  have he : square (u • x) = u^2 * square x := by
    simp only [square_eq,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    ring
  rw [he]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hu) hx.2

theorem region_smul {x : Point 2} {u T b : ℝ} (hu : 0 < u) (hx : x ∈ region T b) :
    u • x ∈ region (u*T) (u*b) := by
  constructor
  · rw [mul_smul,← smul_sub]
    exact future_smul_pos hu hx.1
  · rw [← mul_add,mul_smul,← smul_sub]
    exact future_smul_pos hu hx.2

theorem region_image {u : ℝ} (hu : 0 < u) (T b : ℝ) :
    (fun x => u • x) '' region T b = region (u*T) (u*b) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hx => region_smul hu hx) ?_
  intro x hx
  have he := region_smul (inv_pos.mpr hu) hx
  rw [inv_mul_cancel_left₀ hu.ne',inv_mul_cancel_left₀ hu.ne'] at he
  exact ⟨_,he,smul_inv_smul₀ hu.ne' _⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)

theorem completedRegion_scale {u : ℝ} (hu : 0 < u) (O : Set (Point 2)) :
    Wedge.conjugate (dilationUnitary hR hs u) (completedRegion hμ hR O) =
      completedRegion hμ hR ((fun x => u • x) '' O) := by
  have hv : Edge.Relabel R (dilationUnitary hR hs u) (Edge.scaleLetter Δ (Real.log u)) :=
    scaleGroup_vector hR hs _
  unfold completedRegion
  rw [Completion.scale _ hv hμ hR,Real.exp_log hu,Set.image_image,Set.image_image]
  simp only [map_smul]

theorem completed_scale {u : ℝ} (hu : 0 < u) (T b : ℝ) :
    Wedge.conjugate (dilationUnitary hR hs u) (completed hμ hR T b) =
      completed hμ hR (u*T) (u*b) := by
  rw [completed,completedRegion_scale hμ hR hs hu,region_image hu]
  rfl

theorem centered_scale : AlgebraScale hR hs (centeredAlgebra hμ hR) := by
  intro c h hc hh
  rw [centeredAlgebra_eq hμ hR hc,centeredAlgebra_eq hμ hR (mul_pos hc hh),
    completed_scale hμ hR hs hh,mul_neg,mul_left_comm h,mul_comm h c]

theorem centered_conformal
    {d : CommonDomain hR hs (fun s => (centeredAlgebra hμ hR s).action)}
    {r : ℝ} (hc : HeatedCore (N := centeredAlgebra hμ hR) d r) (hr : 0 < r)
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K :=
  hc.conformal hr (centered_magnetic hμ hR) (centered_fits hμ hR)
    (centered_scale hμ hR hs) hK hμ

end UniqueCFT.Diamond.Future
end
