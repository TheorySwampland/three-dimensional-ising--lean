module

public import UniqueCFT.Conformal.Domain.PlaneTransfer

/-! Constructing the actual sharp-time operators from the zero-plane
record. The estimates concern multiplication in the joint field law
before conditioning. Symmetry on heat vectors follows pointwise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Entropy.Planar GNS.Spectrum
open QFTInfra.Foundation QFTModel.Ising3D
open scoped InnerProductSpace

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U}

/-- The sharp-time record, indexed by the restriction of a test to a
time slice. All values are random variables on the initial plane. -/
structure Reading {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω] (μ : Measure Ω) where
  value : RealTest →ₗ[ℝ] ℝ → Lp ℝ 2 μ
  measurable : ∀ f s, AEStronglyMeasurable[m] (value f s) μ
  same : ∀ f g : RealTest, ∀ s r : ℝ,
    (∀ z : Point 2, z 0 = s → f z = g (z + (r-s) • time)) → value f s = value g r

/-- A joint L² estimate for the receiving vector and the initial reading. -/
structure Estimate (F : Reading m μ) (Y : ℝ → E → Lp ℂ 2 μ) where
  exponent : ℝ
  subcritical : exponent < 1
  bound : ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : RealTest, Within L f →
    ∀ s : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      JointBound (F.value f s) (Y t x) (C * size f * t^(-exponent) * ‖x‖)

namespace Reading

variable (F : Reading m μ) (J : E ≃ₗᵢ[ℂ] Space m μ)

def field : RealTest →ₗ[ℝ] ℝ → E → E where
  toFun f s x := J.symm (multiply (J x) (F.value f s))
  map_add' f g := by
    funext s x
    simp only [map_add, Pi.add_apply]
  map_smul' c f := by
    funext s x
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact (J.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul _ _

omit [CompleteSpace E] in
theorem field_apply (f : RealTest) (s : ℝ) (x : E) :
    J (F.field J f s x) = multiply (J x) (F.value f s) :=
  J.apply_symm_apply _

end Reading

namespace Estimate

variable [Fact (m ≤ m₀)] [IsFiniteMeasure μ]
    {F : Reading m μ} {J : E ≃ₗᵢ[ℂ] Space m μ} {Y : ℝ → E → Lp ℂ 2 μ}
    (P : Estimate F Y) (T : Transfer (groupHeat hU) J Y)

include P T in
theorem product {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ)
    {x : E} (hx : x ∈ core (groupHeat hU)) :
    Product (F.value f s) (J x) (J (F.field J f s x)) := by
  obtain ⟨L,hL,hs⟩ := within_of_compact hf
  obtain ⟨_,_,hb⟩ := P.bound L hL
  obtain ⟨t,ht,x,rfl⟩ := small_time hx
  obtain ⟨y,hy,_⟩ := projected (F.measurable f s) (hb f hs s t ht x)
  rw [F.field_apply, T.project _ ht, hy.multiply_eq]
  exact hy

def spatial (P : Estimate F Y) (T : Transfer (groupHeat hU) J Y) :
    Spatial hU (F.field J) where
  exponent := P.exponent
  subcritical := P.subcritical
  same f g s r h x _ := by
    apply J.injective
    rw [F.field_apply, F.field_apply, F.same f g s r h]
  symmetric f hf s x hx y hy := by
    rw [← J.inner_map_map, ← J.inner_map_map x]
    exact (P.product T hf s hx).symmetric (P.product T hf s hy)
  estimate L hL := by
    obtain ⟨C,hC,hb⟩ := P.bound L hL
    refine ⟨C,hC,fun f hf s t ht x => ?_⟩
    obtain ⟨y,hy,hn⟩ := projected (F.measurable f s) (hb f hf s t ht x)
    rw [← J.norm_map (F.field J f s _), F.field_apply, T.project _ ht, hy.multiply_eq]
    exact hn

end Estimate
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
