module

public import UniqueCFT.Lattice.Report.Polymer.Space
public import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.Cauchy

/-! Completeness follows from the pointwise closure of an atomic
ball. Norm convergence therefore retains even the stronger weights
whenever the costs stay bounded in those weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Space

open QFTModel.Ising3D Set Filter Metric
open scoped Classical Topology

variable {A : Type} {r s C : ℝ} [Fact (1 < r)]

theorem read_tendsto {ι : Type*} {l : Filter ι}
    {z : ι → Space A r} {v : Space A r} (hz : Tendsto z l (𝓝 v)) (a : Site → A) :
    Tendsto (fun j => read r a (z j)) l (𝓝 (read r a v)) :=
  ((read r a).continuous.tendsto _).comp hz

theorem closed_ball (s C : ℝ) :
    IsClosed {z : Space A r | Controlled s (fun a => read r a z) C} := by
  apply IsSeqClosed.isClosed
  intro z v h hz
  exact Controlled.limit (fun n a => read r a (z n)) (fun _ => C) h
    (read_tendsto hz) tendsto_const_nhds

instance complete : CompleteSpace (Space A r) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro z hz
  choose f hf using fun a : Site → A =>
    cauchySeq_tendsto_of_complete ((read r a).uniformContinuous.comp_cauchySeq hz)
  obtain ⟨C,hC⟩ := hz.norm_bddAbove
  have hg : Controlled r f C :=
    Controlled.limit (fun n a => read r a (z n)) (fun _ => C)
      (fun n => ((z n).controlled C).mpr (hC ⟨n,rfl⟩)) hf tendsto_const_nhds
  refine ⟨hg.lift,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply ((z n-hg.lift).controlled _).mp
  refine Controlled.limit (fun k a => read r a (z n - z (k+N))) (fun _ => ε/2) ?_ ?_
    tendsto_const_nhds
  · intro k
    apply (controlled _ _).mpr
    rw [← dist_eq_norm]
    exact (hN n hn (k+N) (Nat.le_add_left _ _)).le
  intro a
  simp only [map_sub,Controlled.read_lift]
  exact ((hf a).comp (tendsto_add_atTop_nat N)).const_sub _

variable [Fact (1 < s)]

def restrict (h : r ≤ s) : Space A s →L[ℂ] Space A r :=
  LinearMap.mkContinuous
    ({ toFun := fun z : Space A s =>
        (z.self.smaller (zero_le_one.trans (lower r)) h).lift
       map_add' := fun z v => ext fun a => map_add (read s a) z v
       map_smul' := fun c z => ext fun a => map_smul (read s a) c z } :
      Space A s →ₗ[ℂ] Space A r)
    1 (fun z => by
      rw [one_mul]
      exact (z.self.smaller (zero_le_one.trans (lower r)) h).norm_lift)

@[simp] theorem read_restrict (h : r ≤ s) (z : Space A s) (a : Site → A) :
    read r a (restrict h z) = read s a z := rfl

theorem restrict_injective (h : r ≤ s) : Function.Injective (restrict (A := A) h) :=
  fun _ _ hz => ext fun a => congrArg (read r a) hz

theorem norm_restrict (h : r ≤ s) (z : Space A s) : ‖restrict h z‖ ≤ ‖z‖ :=
  (z.self.smaller (zero_le_one.trans (lower r)) h).norm_lift

end UniqueCFT.Report.Polymer.Space
end
