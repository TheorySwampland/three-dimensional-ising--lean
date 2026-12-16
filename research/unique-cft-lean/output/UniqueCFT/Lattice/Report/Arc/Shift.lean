module

public import UniqueCFT.Lattice.Report.Arc.ShiftLimit
public import UniqueCFT.Lattice.Report.Arc.ShiftTower
public import UniqueCFT.Lattice.Report.Arc.PosteriorRapid
public import UniqueCFT.Lattice.Report.Null.DenseExt

/-! Shift covariance of the infinite reverse posterior. The outer
posterior uses twice the interior radius. Its polynomial losses
are absorbed by the rapid convergence of the interior posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Filter
open Projection (shift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

local instance (priority := high) shiftTopology (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

namespace Solved

variable (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (hg : MassGrowth w a q T) (i : Site)

include h hc ho hg

theorem scalar_shift (l : A →ₗ[ℝ] ℝ) :
    (shiftMap Y i).comp (scalar w a q T l) = (scalar w a q T l).comp (shiftMap Y (n • i)) := by
  obtain ⟨_,hs⟩ := h.scalar_limit l
  have ht (d : Site) : Continuous (shiftMap Y d) :=
    continuous_of_gauge _ fun p => ⟨p,_,fun f => shiftMap_bound d f p⟩
  refine localized_ext a ((ht i).comp hs.continuous) (hs.continuous.comp (ht _)) ?_
  intro m f hf hb
  refine Subtype.ext (funext fun x => ?_)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,shiftMap_apply]
  let e : Site → Y := fun _ => a
  let F := fun y => algebraMap ℝ A (f.val y)
  let u := fun j v => expect w a q T j (shift i x) (shift (n • i) v) F
  let z := eval (shift i x) (reverse w a q T (1 ⊗ₜ[ℝ] f))
  have hz : (scalar w a q T l f).val (shift i x) = l z :=
    tendsto_nhds_unique (hs.limit f (shift i x) e) ((h.limit_tmul 1 f (shift i x) e l).congr
      fun j => by simp only [row_expect,eval_tmul,Algebra.algebraMap_eq_smul_one])
  have hu : Tendsto (fun j => l (expect w a q T (2*j) x e (u j))) atTop (𝓝 (l z)) := by
    refine hg.limit x e l u z ?_
    obtain ⟨M,_,hr⟩ := h.rapid
    intro r p
    obtain ⟨C,hC,hb'⟩ := hr r p
    exact ⟨C,hC,(eventually_ge_atTop (M*(m+1))).mono fun j hj y => hb' j m hj _ _ f hf hb⟩
  have h2 : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 2*j by omega) tendsto_id
  rw [hz]
  refine tendsto_nhds_unique (hu.congr' ?_) ((hs.limit (shiftMap Y (n • i) f) x e).comp h2)
  filter_upwards [eventually_ge_atTop (latticeRadius i)] with j hj
  rw [Function.comp_apply,row_expect]
  exact congrArg l (expect_shift w a q T hc ho i (show j + latticeRadius i ≤ 2*j by omega)
    x e F).symm

theorem shift_of_growth (f : A ⊗[ℝ] ↥(localized Y)) :
    shiftA A Y i (reverse w a q T f) = reverse w a q T (shiftA A Y (n • i) f) := by
  induction f using TensorProduct.inductionOn with
  | tmul c f =>
    refine eval_ext fun x => ?_
    rw [shiftA_eval,mul_apply,shiftA,LinearMap.baseChange_tmul,mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun y : ↥(localized Y) => y.val x • (Module.finBasis ℝ A j*c))
      (LinearMap.congr_fun (h.scalar_shift hc ho hg i _) f)
  | add f g hf hg' => rw [map_add,map_add,map_add,map_add,hf,hg']

end Solved

end UniqueCFT.Report.Arc.Posterior
end
