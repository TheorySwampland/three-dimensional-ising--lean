module

public import UniqueCFT.Conformal.Domain.Spacetime
public import UniqueCFT.Conformal.Domain.WordSmooth
public import UniqueCFT.Conformal.Diamond.WordLocal

/-! Identification of a heat-regularized spacetime field with the
algebraic field on Wightman words. It is enough to identify the scalar
matrix elements in the zero-heat limit. The strong limit follows
independently from the summable estimate on heat differences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D Filter Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E}
variable {R : WightmanFamily 2} {S : Heat (GNS.timeGroup R time)}

/-- A realization of a compact test f by a closed operator F, together
with its regularized evaluations. The preferred estimate on the latter
comes from a spatial family via SliceEstimate.spacetime. -/
structure ClosedField (S : Heat U) (F : E → E) where
  domain : Set E
  closed : IsClosed ((fun x => (x, F x)) '' domain)
  symmetric : ∀ x ∈ domain, ∀ y ∈ domain, ⟪x, F y⟫_ℂ = ⟪F x, y⟫_ℂ
  exponent : ℝ
  constant : ℝ
  subcritical : exponent < 1
  nonneg : 0 ≤ constant
  heat : HeatField S exponent constant
  regular : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, S.T t x ∈ domain ∧ F (S.T t x) = heat.value t x

/-- Agreement with the given Wightman distribution is required only
on the matrix elements of the regularized field. -/
def TestField (S : Heat (GNS.timeGroup R time)) (f : RealTest)
    (F : GNS.space R → GNS.space R) :=
  {T : ClosedField S F // ∀ u v : List RealTest,
    Tendsto (fun n => ⟪GNS.vector R u, T.heat.value (HeatField.scale n) (GNS.vector R v)⟫_ℂ)
      atTop (𝓝 (GNS.moment R.W (u.reverse ++ (f :: v))))}

namespace TestField

variable {f : RealTest} {F : GNS.space R → GNS.space R} (A : TestField S f F)

theorem domain_mem {x : GNS.space R} (hx : x ∈ (GNS.timeGroup R time).generatorDomain) :
    x ∈ A.val.domain :=
  (A.val.heat.limit_of_closed A.val.nonneg A.val.subcritical A.val.closed A.val.regular hx).1

theorem tendsto {x : GNS.space R} (hx : x ∈ (GNS.timeGroup R time).generatorDomain) :
    Tendsto (fun n => A.val.heat.value (HeatField.scale n) x) atTop (𝓝 (F x)) :=
  (A.val.heat.limit_of_closed A.val.nonneg A.val.subcritical A.val.closed A.val.regular hx).2

include A in
theorem energy_bound :
    EnergyBound (GNS.timeGroup R time).generatorDomain (energy (GNS.timeGroup R time)) F :=
  A.val.heat.bound_of_limit A.val.nonneg A.val.subcritical fun _ hx => A.tendsto hx

include A in
theorem acts (v : List RealTest) : F (GNS.vector R v) = GNS.vector R (f :: v) := by
  apply (GNS.family R).eq_of_vector_inner
  intro u
  change ⟪GNS.vector R u, F (GNS.vector R v)⟫_ℂ =
    ⟪GNS.vector R u, GNS.vector R (f :: v)⟫_ℂ
  rw [GNS.inner_vector]
  have h := A.tendsto (GNS.vector_mem_generatorDomain R time v)
  exact tendsto_nhds_unique
    ((tendsto_const_nhds (x := GNS.vector R u)).inner (𝕜 := ℂ) h) (A.property u v)

end TestField

open scoped Classical in
/-- Only compact tests require analytic data. On other tests one can
use the existing algebraic action on the word domain. -/
def completeField (R : WightmanFamily 2) (F : RealTest → GNS.space R → GNS.space R)
    (f : RealTest) : GNS.space R → GNS.space R :=
  if HasCompactSupport (f : Point 2 → ℝ) then F f else (GNS.family R).algebraicField f

theorem completeField_compact {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (F : RealTest → GNS.space R → GNS.space R) : completeField R F f = F f := by
  classical
  simp only [completeField, ite_eq_left hf]

theorem acts_completeField {F : RealTest → GNS.space R → GNS.space R}
    (A : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) → TestField S f (F f)) :
    GNS.Acts R (completeField R F) := by
  classical
  intro f u
  by_cases hf : HasCompactSupport (f : Point 2 → ℝ)
  · rw [completeField_compact hf]
    exact (A f hf).acts u
  · rw [completeField, ite_eq_right hf]
    exact GNS.algebraic_acts R f u

end UniqueCFT.Diamond.Domain
end
