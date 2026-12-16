module

public import UniqueCFT.Conformal.Domain.PlaneField

/-! The matrix element of a regularized magnetic insertion is a
single scalar integral in the joint field law. Orthogonal projection
disappears because the first vector is already a plane reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Entropy.Planar GNS.Spectrum
open QFTInfra.Foundation QFTModel.Ising3D
open scoped InnerProductSpace Topology ComplexConjugate

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [Fact (m ≤ m₀)] [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U}
    {J : E ≃ₗᵢ[ℂ] Space m μ} {Y : ℝ → E → Lp ℂ 2 μ}
    {F : Reading m μ} {f : RealTest} {t : ℝ}

theorem projection_product {g : Lp ℝ 2 μ} {y z : Lp ℂ 2 μ}
    (hg : AEStronglyMeasurable[m] g μ) (hz : z =ᵐ[μ] (g : Ω → ℝ) • (y : Ω → ℂ)) :
    Product g ((lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto y)
      ((lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto z) := by
  have hi := ((Lp.memLp z).integrable (by norm_num)).congr hz
  have hh := (projection_conditional (m := m) z).trans ((condExp_congr_ae hz).trans
    (condExp_smul_of_aestronglyMeasurable_left hg hi ((Lp.memLp y).integrable (by norm_num))))
  exact hh.trans ((EventuallyEq.rfl (f := (g : Ω → ℝ))).smul
    (projection_conditional (m := m) y).symm)

namespace Estimate

variable (P : Estimate F Y) (T : Transfer (groupHeat hU) J Y)
include P T

theorem matrix (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ)
    (ht : t ∈ Ioc (0 : ℝ) 1) (x y : E) :
    ⟪x,F.field J f s ((groupHeat hU).T t y)⟫_ℂ =
      ∫ ω, conj ((J x).val ω) * (F.value f s ω : ℂ) * Y t y ω ∂μ := by
  obtain ⟨L,hL,hs⟩ := within_of_compact hf
  obtain ⟨_,_,hb⟩ := P.bound L hL
  obtain ⟨z,hz,_⟩ := hb f hs s t ht y
  have hp := projection_product (F.measurable f s) hz
  rw [← J.inner_map_map, F.field_apply, T.project _ ht, hp.multiply_eq,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz] with ω hω
  have h : z ω = F.value f s ω • Y t y ω := hω
  rw [h, RCLike.inner_apply, Complex.real_smul]
  ring

theorem integrated_matrix (hf : HasCompactSupport (f : Point 2 → ℝ))
    (ht : t ∈ Ioc (0 : ℝ) 1) (x y : E) :
    ⟪x,smear U (F.field J f) ((groupHeat hU).T t y)⟫_ℂ =
      ∫ s : ℝ, ∫ ω, conj ((J (U.U (-s) x)).val ω) *
        (F.value f s ω : ℂ) * Y t (U.U (-s) y) ω ∂μ := by
  let G := Classical.choice ((P.spatial T).exists_slice hf)
  rw [smear, ← integral_inner (G.integrable (mem_core _ ht.1 y))]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only [evolved]
  rw [← inner_group U (-s), ← ContinuousLinearMap.comp_apply (U.U (-s)) (U.U s),
    ← U.add, neg_add_cancel, U.zero, one_apply_eq_self, ← (groupHeat hU).commute t ht.1.le]
  exact P.matrix T hf s ht _ _

end Estimate
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
