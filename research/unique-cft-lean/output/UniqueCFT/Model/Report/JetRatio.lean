module

public import UniqueCFT.Model.Report.JetRotation
public import UniqueCFT.Lattice.Report.Arc.Wide.Ratio
public import UniqueCFT.Lattice.Report.Arc.TaylorMap

/-! Identify the actual derivative of the analytic chart over the
coefficient algebra with an insertion. The derivative of the raw
chart uses the common ultrafilter. Both reversal projections are
then restored exactly on the original radial readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Filter Null QFTModel.Ising3D Arc
open scoped TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (q : A ⊗[ℝ] M.E)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

def embedArc := M.J.toLinearMap.baseChange A q

omit [FiniteDimensional ℝ A] in
theorem embed_base (hq : coefficient b.residue.toLinearMap q = M.x) :
    Resampling.realPart b (M.embedArc q) = q₀ := by
  rw [Resampling.realPart,embedArc,coefficient_baseChange,hq]
  exact M.point

theorem read_taylor {f : M.E → M.E} (hf : AnalyticAt ℝ f M.x)
    (hq : coefficient b.residue.toLinearMap q = M.x)
    (h : M.E) (l : A →ₗ[ℝ] ℝ) (z : Site → P.menu.A) :
    read w z (coefficient l (M.embedArc (taylorMap b q f (1 ⊗ₜ[ℝ] h)))) =
      l (taylor b q (fun u => read w z (M.J (fderiv ℝ f u h)))) := by
  rw [embedArc,coefficient_baseChange]
  exact taylorMap_read b q f (hq.symm ▸ hf) l ((read w z).comp M.J) h

theorem raw_ratio (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs) (hc : Resampling.RegularEnergy w a (M.embedArc q))
    (ho : Odd n) (h : M.E) :
    Ratio w a (Wide.pushed b D (M.embedArc q) (M.J h))
      (M.embedArc (taylorMap b q M.raw (1 ⊗ₜ[ℝ] h))) := by
  have ht : Tendsto (fun j : ℕ => 8*j) M.U atTop :=
    (tendsto_atTop_mono (fun j => show j ≤ 8*j by omega) tendsto_id).mono_left M.cofinal
  refine Wide.ratio_of_limit b D _ _ ((M.embed_base b q hq).symm ▸ hu) hc ho ht ?_
  intro l z
  rw [M.read_taylor b q M.raw_analytic hq]
  exact M.coordinate_limit b q hq h l z

theorem rotated_ratio (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs) (hc : Resampling.RegularEnergy w a (M.embedArc q))
    (ho : Odd n) (hr : M.rotate.toLinearMap.baseChange A q = q) (h : M.E) :
    Ratio w a (spinAverage P.menu.flip (Wide.pushed b D (M.embedArc q) (M.J (M.rotate h))))
      (M.embedArc (taylorMap b q M.R (1 ⊗ₜ[ℝ] h))) := by
  intro l z
  have he := (M.raw_ratio b q hq hu hc ho (M.rotate h)).rotate l z
  rw [coefficient_baseChange,ContinuousLinearMap.coe_coe,Projection.read_symmetry,
    M.read_taylor b q M.raw_analytic hq,M.read_taylor b q M.raw_analytic hq,
    M.read_taylor b q M.raw_analytic hq] at he
  rw [M.read_taylor b q M.analytic hq,M.coordinate_projection' b q hq hr,
    map_smul,map_add,map_sub]
  exact he

end UniqueCFT.Report.Radial.JetChart
end
