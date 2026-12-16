module

public import UniqueCFT.Model.Report.JetChart
public import UniqueCFT.Lattice.Report.Arc.Output.Relabel
public import UniqueCFT.Lattice.Report.Arc.Wide.Trial
public import UniqueCFT.Lattice.Report.Arc.WideLimit
public import UniqueCFT.Lattice.Report.Arc.ExpLimit
public import UniqueCFT.Lattice.Report.Arc.TaylorValue

/-! Before projection the output of the analytic chart is the
logarithm of the true posterior likelihood ratio, on every finite
coefficient algebra. -/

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
set_option maxHeartbeats 650000

def rawRead (x : Site → P.menu.A) := taylor b q (fun u => read w x (M.J (M.raw u)))

theorem raw_coordinates (hq : coefficient b.residue.toLinearMap q = M.x) :
    Output.Coordinates w (M.J.toLinearMap.baseChange A (taylorValue b q M.raw))
      (M.rawRead b q) := by
  intro l x
  have hr : AnalyticAt ℝ M.raw (coefficient b.residue.toLinearMap q) := hq.symm ▸ M.raw_analytic
  rw [coefficient_baseChange]
  exact taylorValue_read b q hr l ((read w x).comp M.J)

theorem raw_limit (hq : coefficient b.residue.toLinearMap q = M.x)
    (x : Site → P.menu.A) (l : A →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (taylor b (M.J.toLinearMap.baseChange A q) (D.trial (8*j) x))) M.U
      (𝓝 (l (M.rawRead b q x))) := by
  refine taylor_limit b q M.J l hq ?_
  intro k v
  let L := (read w x).comp M.J
  change Tendsto _ (M.U : Filter ℕ) (𝓝 (iteratedFDeriv ℝ k (L ∘ M.raw) M.x v))
  rw [L.iteratedFDeriv_comp_left (show ContDiffAt ℝ k M.raw M.x from M.raw_analytic.contDiffAt)
    (i := k) le_rfl]
  exact M.jet k v x

theorem raw_normalized (hq : coefficient b.residue.toLinearMap q = M.x)
    (x : Site → P.menu.A) : M.rawRead b q (Function.update x 0 a) = 0 := by
  apply (Module.finBasis ℝ A).ext_elem
  intro i
  let l := (Module.finBasis ℝ A).coord i
  change l (M.rawRead b q (Function.update x 0 a)) = l 0
  refine tendsto_nhds_unique (M.raw_limit b q hq (Function.update x 0 a) l)
    (tendsto_const_nhds.congr fun j => ?_)
  have he : D.trial (8*j) (Function.update x 0 a) = fun _ => 0 := by
    funext v
    rw [Step.trial,Function.update_self,sub_self]
  simp only [he,taylor_const,map_zero]

theorem origin (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs)
    (hc : Resampling.Compatible w a (M.J.toLinearMap.baseChange A q)) (ho : Odd n) :
    let u := M.J.toLinearMap.baseChange A q
    Output.Origin w a u (report b D u) (M.rawRead b q) := by
  intro u x c
  let T := report b D u
  let v (j : ℕ) (y : Site → P.menu.A) := taylor b u (D.trial (8*j) y)
  let z := Function.update x 0 c
  let f := Posterior.single T 0 (x 0) c
  have hl (l : A →ₗ[ℝ] ℝ) : Tendsto (fun j => l (v j z - v j x)) M.U
      (𝓝 (l (M.rawRead b q z - M.rawRead b q x))) := by
    simp only [map_sub]
    exact (M.raw_limit b q hq z l).sub (M.raw_limit b q hq x l)
  have hh : Resampling.realPart b u ∈ D.inputs := by
    rw [Resampling.realPart,show u = M.J.toLinearMap.baseChange A q from rfl,coefficient_baseChange,
      ContinuousLinearMap.coe_coe,hq,M.point]
    exact hu
  have ht : Tendsto (fun j : ℕ => 8*j) M.U atTop := by
    refine (tendsto_atTop_mono (f := fun j : ℕ => j) (fun j => ?_) tendsto_id).mono_left M.cofinal
    omega
  apply (Module.finBasis ℝ A).ext_elem
  intro i
  let l := (Module.finBasis ℝ A).coord i
  refine tendsto_nhds_unique (expRing_limit b hl l)
    (((Wide.limit D hh (report_matches b D u) hc ho f x (fun _ => a) l).comp ht).congr
      fun j => ?_)
  simp only [Function.comp_apply,v,z,f,T,Wide.trial_ratio,Posterior.eval_single]

end UniqueCFT.Report.Radial.JetChart
end
