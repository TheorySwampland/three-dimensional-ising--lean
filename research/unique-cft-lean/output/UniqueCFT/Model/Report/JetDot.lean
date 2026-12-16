module

public import UniqueCFT.Model.Report.JetRatio
public import UniqueCFT.Lattice.Report.Arc.TaylorTransport
public import UniqueCFT.Lattice.Report.Arc.Wide.Dot

/-! Differentiate a stationary arc of the true chart. Localized
densities are recovered from the first iterate. Thus no radial
exponent is lost when the given direction is only a rapid reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Null QFTModel.Ising3D Arc
open scoped TensorProduct Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Z : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D Z q₀)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (H : Differential A B) (q : A ⊗[ℝ] M.E)

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem embed_component (L : A →ₗ[ℝ] B) :
    L.rTensor _ (M.embedArc q) = M.embedArc (L.rTensor _ q) := by
  unfold embedArc
  induction q using TensorProduct.inductionOn with
  | tmul r y => rw [LinearMap.baseChange_tmul,LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul,LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

variable (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs) (hc : Resampling.RegularEnergy w a (M.embedArc q))
    (ho : Odd n) (hr : M.rotate.toLinearMap.baseChange A q = q)
    (hf : taylorValue b q M.R = q)

include hr in
omit [FiniteDimensional ℝ B] in
theorem fixed_direction (i : Slots A) : M.rotate (directions q i) = directions q i := by
  have h := congrArg (coefficient ((Module.finBasis ℝ A).coord i)) hr
  rw [coefficient_baseChange] at h
  exact h

include hr in
omit [FiniteDimensional ℝ A] in
theorem fixed_component (L : A →ₗ[ℝ] B) :
    M.rotate.toLinearMap.baseChange B (L.rTensor _ q) = L.rTensor _ q := by
  apply sub_eq_zero.mp
  apply coefficient_ext
  intro l
  have h := congrArg (coefficient (l.comp L)) hr
  rw [coefficient_baseChange] at h
  rw [map_sub,coefficient_baseChange,coefficient_apply,h,sub_self]

include hq hf in
theorem stationary_dot :
    (∑ i, H.dot (Module.finBasis ℝ A i) •
      M.embedArc (taylorMap c (H.project.toLinearMap.rTensor _ q) M.R
        (1 ⊗ₜ[ℝ] directions q i))) = H.dot.rTensor _ (M.embedArc q) := by
  have h := taylorValue_dot b c H q (f := M.R) (hq.symm ▸ M.analytic)
  rw [hf,taylorTangent_end] at h
  rw [M.embed_component, h,dot_decompose]
  simp only [map_sum,map_smul,embedArc]

include hq hu hc ho hr hf

theorem arc_density :
    let t := H.project.toLinearMap.rTensor _ (M.embedArc q)
    let T := report b D (M.embedArc q)
    let R := Posterior.reverse w a t (T.project c H.project)
    let I := H.insertion c T R 0 (unit B P.menu.A)
    let u := H.dot.rTensor _ (M.embedArc q)
    Ratio w a (spinAverage P.menu.flip
      (transported n R ((root w a).baseChange B u) I)) u := by
  dsimp only
  rw [report_project_eq,Wide.pushed_dot,spinAverage_sum]
  conv_rhs => rw [← M.stationary_dot b c H q hq hf]
  apply Ratio.sum
  intro i
  apply Ratio.smul
  have hx : coefficient c.residue.toLinearMap (H.project.toLinearMap.rTensor _ q) = M.x := by
    rw [Jet.project_origin b q c H.project,hq]
  have he : Resampling.RegularEnergy w a (M.embedArc (H.project.toLinearMap.rTensor _ q)) := by
    intro l
    rw [← M.embed_component,coefficient_apply]
    exact hc _
  have h := M.rotated_ratio c _ hx hu he ho (M.fixed_component q hr _) (directions q i)
  rw [M.fixed_direction q hr,← M.embed_component] at h
  have hz : directions (M.embedArc q) i = M.J (directions q i) := by
    rw [directions,embedArc,coefficient_baseChange]
    rfl
  rw [hz]
  exact h

include c in
theorem arc_ratio :
    ∃ V : Local B P.menu.A, Ratio w a V (H.dot.rTensor _ (M.embedArc q)) :=
  ⟨_,M.arc_density b c H q hq hu hc ho hr hf⟩

end UniqueCFT.Report.Radial.JetChart
end
