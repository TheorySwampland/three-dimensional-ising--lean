module

public import IsingI.Cluster

/-! Consequences of the empty first block in polynomial clustering. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open Filter MeasureTheory
open scoped Topology

section Stationary

variable {μ : FieldLaw} {M : MomentDistribution} {n : ℕ}

/-- The joint distributions representing the same field law are unique,
including at coincident insertions. -/
theorem momentDistribution_unique {M' : MomentDistribution}
    (hr : RepresentsFieldMoments μ M) (hr' : RepresentsFieldMoments μ M') : M = M' := by
  funext n
  exact eq_of_eqOn_realTensors schwartzTensorDensity fun _ _ h =>
    (hr.apply_realTensor h).trans (hr'.apply_realTensor h).symm

/-- The empty first block makes the cluster property imply stationarity
of every mixed moment. A fixed translation preserves convergence to infinity. -/
theorem mixedMoment_translate_of_cluster
    (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ)
    (f : Fin n → RealTest) (v : Point 2) :
    mixedMoment μ (fun i => (f i).compSubConstCLM ℝ v) = mixedMoment μ f := by
  have hlim (g : Fin n → RealTest) :
      Tendsto (fun a : Point 2 => mixedMoment μ (fun i => (g i).compSubConstCLM ℝ a))
        (cocompact (Point 2)) (𝓝 (mixedMoment μ g)) := by
    simpa [mixedMoment] using
      hcl 0 n Fin.elim0 g (fun a i => (g i).compSubConstCLM ℝ a) (fun _ _ _ => rfl)
  have hshift : Tendsto (fun a => v + a) (cocompact (Point 2)) (cocompact (Point 2)) :=
    (Homeomorph.addLeft v).map_cocompact.le
  apply tendsto_nhds_unique (hlim (fun i => (f i).compSubConstCLM ℝ v))
  simpa only [SchwartzMap.compSubConstCLM_comp, Function.comp_def] using
    (hlim f).comp hshift

/-- The cluster hypothesis alone forces the full translation identity,
including on joint tests that meet a coincidence diagonal. -/
theorem moment_translate_of_cluster (hr : RepresentsFieldMoments μ M)
    (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ)
    (F : Test 2 n) (v : Point 2) :
    M n (F.compSubConstCLM ℂ (fun _ => v)) = M n F := by
  let L : Test 2 n →L[ℂ] Test 2 n := SchwartzMap.compSubConstCLM ℂ (fun _ => v)
  have heq : (M n).comp L = M n := by
    apply eq_of_eqOn_realTensors schwartzTensorDensity
    intro f t ht
    have htv : IsRealTensor (fun i => (f i).compSubConstCLM ℝ v) (L t) :=
      fun x => ht (fun i => x i - v)
    rw [ContinuousLinearMap.comp_apply, hr.apply_realTensor htv, hr.apply_realTensor ht,
      mixedMoment_translate_of_cluster hcl]
  exact DFunLike.congr_fun heq F

end Stationary

end IsingI
end
