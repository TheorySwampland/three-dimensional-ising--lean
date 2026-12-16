module

public import UniqueCFT.Model.Report.Null.RealMode
public import UniqueCFT.Lattice.Report.Arc.PosteriorLimit
public import UniqueCFT.Lattice.Report.Arc.PosteriorResidue
public import UniqueCFT.Lattice.Report.Null.Resampling.Result

/-! The residue of the conditional operator is the real coarse
transfer on rapidly localized tests. Thus the perturbation maps
the entire tensor space into the first ideal layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

namespace Base

omit [FiniteDimensional ℝ A] in
theorem annihilates.first {l : A →ₗ[ℝ] ℝ} (hl : B.annihilates 1 l) (x : A) :
    l x = B.residue x * l 1 := by
  have hx : x - B.residue x • (1:A) ∈ B.ideal^1 := by
    rw [pow_one]
    change B.residue (x - B.residue x • (1:A)) = 0
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
  have hh := hl _ hx
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh

theorem first_layer {Y : Type} {f : A ⊗[ℝ] ↥(localized Y)}
    (hf : coefficient B.residue.toLinearMap f = 0) : f ∈ B.layer _ 1 := by
  refine mem_of_coefficients fun l hl => Subtype.ext (funext fun x => ?_)
  rw [←eval_coefficient,hl.first]
  have he := eval_coefficient B.residue.toLinearMap x f
  rw [hf] at he
  change B.residue (eval x f) = 0 at he
  rw [he,zero_mul]
  rfl

end Base

theorem posterior_small {u : Space P.menu.A} (hu : u ∈ D.inputs)
    (hq : Resampling.realPart B q = u) (ht : T.Matches D q) (ho : Odd n)
    (h : Arc.Posterior.Solved w a q T) :
    B.Small 1 (Arc.Posterior.reverse w a q T - (coarse hu).baseChange A) := by
  subst u
  intro f
  apply Base.first_layer
  rw [LinearMap.sub_apply,map_sub,coefficient_baseChange,sub_eq_zero]
  exact Subtype.ext (h.reverse_residue D hu ht ho f)

omit [FiniteDimensional ℝ A] in
theorem kernelAt_real (h : Fixed P D.slot μ n D.positive Δ K)
    (hq : Resampling.realPart B q = encoded P μ K w a) :
    Resampling.kernelAt w a (Resampling.realPart B q) =
      rapidNull (kernel w (encoded P μ K w a)) a := by
  rw [hq]
  exact Submodule.ext fun f =>
    Resampling.kernelAt_iff w (h.realized.encoded_spec w a).mem f

end UniqueCFT.Report.Null
end

