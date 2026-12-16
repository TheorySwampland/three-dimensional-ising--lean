module

public import UniqueCFT.Conformal.Domain.PlaneField
public import UniqueCFT.Conformal.Domain.PlaneTruncate

/-! Bounded truncations are enough for spatial locality. Their
strong convergence on each positive heat vector gives the two
sides of the desired weak matrix identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Entropy.Planar GNS.Spectrum
open QFTInfra.Foundation QFTModel.Ising3D
open scoped InnerProductSpace Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [Fact (m ≤ m₀)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U}
    {J : E ≃ₗᵢ[ℂ] Space m μ} {Y : ℝ → E → Lp ℂ 2 μ}
    {N : VonNeumannAlgebra E} {F : Reading m μ}

namespace Reading

variable (F : Reading m μ) (J : E ≃ₗᵢ[ℂ] Space m μ)

def cutoff (f : RealTest) (s : ℝ) (n : ℕ) : E →L[ℂ] E :=
  J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((record (F.measurable f s) n).op.comp J.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace E] in
theorem cutoff_apply (f : RealTest) (s : ℝ) (n : ℕ) (x : E) :
    J (F.cutoff J f s n x) = (record (F.measurable f s) n).op (J x) :=
  J.apply_symm_apply _

omit [CompleteSpace E] in
theorem cutoff_symmetric (f : RealTest) (s : ℝ) (n : ℕ) (x y : E) :
    ⟪F.cutoff J f s n x,y⟫_ℂ = ⟪x,F.cutoff J f s n y⟫_ℂ := by
  rw [← J.inner_map_map, ← J.inner_map_map x, F.cutoff_apply, F.cutoff_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    (record (F.measurable f s) n).selfAdjoint.star_eq]

def TranslatedIn (U : OneParameterUnitaryGroup E) (f : RealTest) (N : VonNeumannAlgebra E) : Prop :=
  ∀ s : ℝ, ∀ n : ℕ, (U.U s).comp ((F.cutoff J f s n).comp (U.U (-s))) ∈ N

end Reading

variable {f : RealTest}

private theorem cancel (U : OneParameterUnitaryGroup E) (s : ℝ) (x : E) :
    U.U (-s) (U.U s x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← U.add, neg_add_cancel, U.zero, one_apply_eq_self]

theorem Reading.TranslatedIn.pair (h : F.TranslatedIn J U f N) (s : ℝ)
    {X : E →L[ℂ] E} (hx : X ∈ N.commutant) (x y : E) (n : ℕ) :
    ⟪F.cutoff J f s n x,U.U (-s) (X (U.U s y))⟫_ℂ =
      ⟪x,U.U (-s) (X (U.U s (F.cutoff J f s n y)))⟫_ℂ := by
  rw [F.cutoff_symmetric]
  have he := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hx _ (h s n)) (U.U s y)
  change U.U s (F.cutoff J f s n (U.U (-s) (X (U.U s y)))) =
    X (U.U s (F.cutoff J f s n (U.U (-s) (U.U s y)))) at he
  rw [cancel] at he
  rw [← he, cancel]

namespace Estimate

variable [IsFiniteMeasure μ] (P : Estimate F Y) (T : Transfer (groupHeat hU) J Y)

include P T

theorem cutoff_limit (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ)
    {x : E} (hx : x ∈ core (groupHeat hU)) :
    Tendsto (fun n => F.cutoff J f s n x) atTop (𝓝 (F.field J f s x)) := by
  have ht := (P.product T hf s hx).truncate_limit (F.measurable f s)
  have he := (J.symm.continuous.tendsto _).comp ht
  rw [J.symm_apply_apply] at he
  exact he

theorem localSlices (hf : HasCompactSupport (f : Point 2 → ℝ))
    (h : F.TranslatedIn J U f N) : LocalSlices (groupHeat hU) (F.field J f) N := by
  intro s X hX x hx y hy
  let V := (U.U (-s)).comp (X.comp (U.U s))
  have h₁ := (P.cutoff_limit T hf s hx).inner (𝕜 := ℂ) (tendsto_const_nhds (x := V y))
  have h₂ := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ)
    ((V.continuous.tendsto _).comp (P.cutoff_limit T hf s hy))
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall (h.pair s hX x y))

end Estimate
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
