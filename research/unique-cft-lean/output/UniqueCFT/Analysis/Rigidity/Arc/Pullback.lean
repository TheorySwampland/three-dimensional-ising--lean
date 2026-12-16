module

public import UniqueCFT.Analysis.Rigidity.Arc.Bound
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-! Pull a ring of germs in real coordinates back to the original
finite-dimensional real space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter Module
open scoped Topology

variable {E X R ι : Type*} [CommRing R]

def reindex {l : Filter X} {k : Filter E} {g : E → X} (hg : Tendsto g k l) :
    Filter.Germ l ℂ →+* Filter.Germ k ℂ where
  toFun f := f.compTendsto g hg
  map_zero' := rfl
  map_one' := rfl
  map_add' f h := Filter.Germ.inductionOn₂ f h fun _ _ => rfl
  map_mul' f h := Filter.Germ.inductionOn₂ f h fun _ _ => rfl

theorem bounded_of_continuous [TopologicalSpace E] {a : E}
    {φ : R →+* Filter.Germ (𝓝 a) ℂ}
    (h : ∀ r, ∃ f : E → ℂ, φ r = ↑f ∧ ContinuousAt f a) :
    BoundedImage φ := by
  intro r
  obtain ⟨f,hf,hc⟩ := h r
  refine ⟨f,hf,‖f a‖+1,by positivity,?_⟩
  exact (hc.norm.eventually (eventually_lt_nhds (lt_add_one ‖f a‖))).mono fun _ hx => hx.le

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def inBasis (b : Basis ι ℝ E) (φ : R →+* Filter.Germ (𝓝 (0:ι → ℝ)) ℂ) :
    R →+* Filter.Germ (𝓝 (0:E)) ℂ :=
  (reindex (g := b.equivFunL) (by simpa using b.equivFunL.continuous.tendsto (0:E))).comp φ

theorem inBasis_eq (b : Basis ι ℝ E) {φ : R →+* Filter.Germ (𝓝 (0:ι → ℝ)) ℂ}
    {r : R} {u : (ι → ℝ) → ℂ} (hu : φ r = ↑u) :
    inBasis b φ r = ↑(fun x => u (b.equivFunL x)) := by
  rw [inBasis,RingHom.comp_apply,hu]
  rfl

theorem inBasis_rep (b : Basis ι ℝ E) {φ : R →+* Filter.Germ (𝓝 (0:ι → ℝ)) ℂ}
    {r : R} {u : E → ℂ} (hu : φ r = ↑(fun y => u (b.equivFunL.symm y))) :
    inBasis b φ r = ↑u := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using inBasis_eq b hu

theorem inBasis_smooth (b : Basis ι ℝ E) {u : (ι → ℝ) → ℂ}
    (hu : ContDiffAt ℝ 1 u 0) :
    ContDiffAt ℝ 1 (fun x => u (b.equivFunL x)) 0 := by
  exact (show ContDiffAt ℝ 1 u (b.equivFunL 0) by simpa using hu).comp _
    b.equivFunL.toContinuousLinearMap.contDiff.contDiffAt

theorem inBasis_bounded (b : Basis ι ℝ E) {φ : R →+* Filter.Germ (𝓝 (0:ι → ℝ)) ℂ}
    (h : ∀ r, ∃ u : (ι → ℝ) → ℂ, φ r = ↑u ∧ ContDiffAt ℝ 1 u 0) :
    BoundedImage (inBasis b φ) := by
  apply bounded_of_continuous
  intro r
  obtain ⟨u,hu,hc⟩ := h r
  exact ⟨_,inBasis_eq b hu,(inBasis_smooth b hc).continuousAt⟩

end UniqueCFT.Rigidity.Arc
end
