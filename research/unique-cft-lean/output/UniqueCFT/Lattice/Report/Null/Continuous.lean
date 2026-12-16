module

public import UniqueCFT.Lattice.Report.Null.Extension
public import UniqueCFT.Lattice.Report.Null.Scalar
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Continuity of the corrected coordinate follows from finite real
components of the reverse map and of the lift of invisible readings.
No continuous projection onto the invisible space is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A E F H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace E]
    {L J : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H}

theorem ScalarRead.sub (hl : ScalarRead L) (hj : ScalarRead J) : ScalarRead (L - J) := by
  intro a l
  simp only [LinearMap.sub_apply,map_sub]
  exact (hl a l).sub (hj a l)

theorem ScalarRead.post (hl : ScalarRead L) (C : A ⊗[ℝ] H →ₗ[A] A ⊗[ℝ] F) :
    ScalarRead (C.comp L) :=
  fun a l => hl a (l.comp (C.restrictScalars ℝ))

theorem ScalarRead.pre [TopologicalSpace F] (hl : ScalarRead L)
    {f : F →ₗ[ℝ] E} (hf : Continuous f) : ScalarRead (L.comp (f.baseChange A)) :=
  fun a l => (hl a l).comp hf

theorem ScalarRead.comp [FiniteDimensional ℝ A] [TopologicalSpace F]
    (hl : ScalarRead L) {R : A ⊗[ℝ] F →ₗ[A] A ⊗[ℝ] E}
    (hr : ContinuousRows R) : ScalarRead (L.comp R) := by
  intro a l
  let b := Module.finBasis ℝ A
  have he (x : F) : l ((L.comp R) (a ⊗ₜ[ℝ] x)) =
      ∑ i, l (L (b i ⊗ₜ[ℝ] coefficient (b.coord i) (R (a ⊗ₜ[ℝ] x)))) := by
    rw [← map_sum,← map_sum,reassemble,LinearMap.comp_apply]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (hl (b i) l).comp (hr a (b.coord i))

theorem scalarRead_baseChange (A : Type) [CommRing A] [Algebra ℝ A] {m : E →ₗ[ℝ] H}
    (hm : ∀ l : H →ₗ[ℝ] ℝ, Continuous (fun x => l (m x))) :
    ScalarRead (m.baseChange A) :=
  fun a l => hm (l.comp (TensorProduct.mk ℝ A H a))

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ H] [PolynormableSpace ℝ E]
    {N : Submodule ℝ E} {D : Mode ℝ E N H} {B : Base A}
    (P : System B (D.scalar A))

def System.regular (hi : D.incl = N.subtype)
    (hm : ∀ l : H →ₗ[ℝ] ℝ, Continuous (fun x => l (D.m x)))
    (hg : Continuous D.G) (hr : ContinuousRows P.R) (hs : ContinuousRows P.σ) :
    Regular P where
  good := ScalarRead
  base := scalarRead_baseChange A hm
  sub := ScalarRead.sub
  forward h := h.comp hr
  inverse h := h.pre hg
  matrix h C := h.post C
  extend := by
    intro k L h hσ
    obtain ⟨J,hj,hk,he⟩ := (h.comp hs).extend hσ
    refine ⟨J,hj,hk,?_⟩
    change ∀ n, J (D.incl.baseChange A n) = _
    rw [hi]
    exact he

theorem System.continuous_marker (hi : D.incl = N.subtype)
    (hm : ∀ l : H →ₗ[ℝ] ℝ, Continuous (fun x => l (D.m x)))
    (hg : Continuous D.G) (hr : ContinuousRows P.R) (hs : ContinuousRows P.σ) :
    ∃ m : Marker P, ScalarRead m.L :=
  (P.regular hi hm hg hr hs).exists_marker

end UniqueCFT.Report.Null
end
