module

public import UniqueCFT.Model.Report.JetCenter

/-! The unprojected and projected value of a stationary jet coincide
as vectors, by faithfulness of the coordinates. Linear inclusion
carries jets fixed by a restriction to fixed jets of the ambient map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Filter Null QFTModel.Ising3D Arc
open scoped TensorProduct Topology

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem include_fixed (b : Base A) (z : A ⊗[ℝ] E) (L : E →L[ℝ] F)
    {f : E → E} {g : F → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap z))
    (hg : AnalyticAt ℝ g (L (coefficient b.residue.toLinearMap z)))
    (he : L ∘ f =ᶠ[𝓝 (coefficient b.residue.toLinearMap z)] g ∘ L)
    (hz : taylorValue b z f = z) :
    taylorValue b (L.toLinearMap.baseChange A z) g = L.toLinearMap.baseChange A z := by
  have hg' : AnalyticAt ℝ g (coefficient b.residue.toLinearMap (L.toLinearMap.baseChange A z)) := by
    rw [coefficient_baseChange]
    exact hg
  apply tensor_ext
  intro l H
  have hh := taylorValue_read b z hf l (H.comp L)
  rw [hz] at hh
  rw [taylorValue_read b _ hg',coefficient_baseChange]
  refine Eq.trans ?_ hh.symm
  rw [←taylor_comp b z L ((H.analyticAt _).comp hg)]
  refine congrArg l (taylor_congr _ _ ?_)
  filter_upwards [he] with y hy
  exact congrArg H hy.symm

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀)
    (b : Base A) (q : A ⊗[ℝ] M.E)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

theorem raw_fixed (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs)
    (hc : Resampling.RegularEnergy w a (M.J.toLinearMap.baseChange A q)) (ho : Odd n)
    (hr : M.rotate.toLinearMap.baseChange A q = q) (hf : taylorValue b q M.R = q) :
    taylorValue b q M.raw = q := by
  apply sub_eq_zero.mp
  apply coefficient_ext
  intro l
  rw [map_sub,sub_eq_zero]
  apply M.faithful
  intro x
  have hh := (M.raw_coordinates b q hq l x).trans
    (M.fixed_coordinates b q hq hu hc ho hr hf l x).symm
  rw [coefficient_baseChange,coefficient_baseChange] at hh
  exact hh

end UniqueCFT.Report.Radial.JetChart
end
