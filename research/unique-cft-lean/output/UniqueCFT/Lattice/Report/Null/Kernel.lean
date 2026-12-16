module

public import UniqueCFT.Lattice.Report.Null.Actual
public import UniqueCFT.Lattice.Report.Speed.Partition
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Recover the single-letter conditional rule directly from the
radial state. Its finite-region resampling is jointly continuous in
the state and the exterior table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter Radial Instrument
open scoped Classical Topology

variable {A : Type} [Fintype A] (w : Weight)

def kernel (u : Space A) (i : Site) (x : Site → A) : Law A :=
  let _ : Nonempty A := ⟨x i⟩
  Speed.gibbs (fun b => read w (Allowed.evaluation i x b) u)

theorem kernel_radial {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s) (a : P.menu.A) :
    kernel w (W.radial w a) = W.conditional := by
  funext i x
  ext b
  rw [W.recover a]
  change Real.exp (read w _ (W.radial w a)) / ∑ d, Real.exp
    (read w (Allowed.evaluation i x d) (W.radial w a)) = _
  simp only [Allowed.read_radial]

variable [TopologicalSpace A] [DiscreteTopology A]

theorem read_table_continuous (u : Space A) :
    Continuous (fun x : Site → A => read w x u) := by
  apply continuous_tsum (f := fun n x => term w x u n) _
    ((summable_geometric_of_lt_one (inv_nonneg.mpr w.pos.le) w.decay).mul_right ‖u‖)
  · exact fun n x => term_le w x u n
  intro n
  exact continuous_const.mul (continuous_of_discreteTopology.comp
    (Finset.continuous_restrict (around 0 n)))

theorem joint_read :
    Continuous (fun p : Space A × (Site → A) => read w p.2 p.1) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hu := (tendsto_iff_dist_tendsto_zero.mp (continuous_fst.tendsto p)).const_mul w.cost
  have hv := tendsto_iff_dist_tendsto_zero.mp
    (((read_table_continuous w p.1).comp continuous_snd).tendsto p)
  have h := hu.add hv
  rw [mul_zero,zero_add] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h
  exact (dist_triangle _ (read w q.2 p.1) _).trans
    (add_le_add (read_dist w q.2 q.1 p.1) le_rfl)

theorem joint_kernel (i : Site) (b : A) :
    Continuous (fun p : Space A × (Site → A) => (kernel w p.1 i p.2).mass b) := by
  let _ : Nonempty A := ⟨b⟩
  have ht (d : A) : Continuous (fun p : Space A × (Site → A) =>
      Real.exp (read w (Allowed.evaluation i p.2 d) p.1)) := by
    have hv : Continuous (fun p : Space A × (Site → A) => Allowed.evaluation i p.2 d) := by
      refine continuous_pi fun j => ?_
      by_cases hj : j = 0
      · subst j
        simp only [Allowed.evaluation,Function.update_self]
        exact continuous_const
      simp only [Allowed.evaluation,Function.update_of_ne hj]
      exact (continuous_apply (j+i)).comp (continuous_snd (X := Space A) (Y := Site → A))
    exact ((joint_read w).comp (continuous_fst.prodMk hv)).rexp
  exact (ht b).div (continuous_finsetSum _ (fun d _ => ht d))
    (fun p => (Speed.partition_pos (fun d => read w (Allowed.evaluation i p.2 d) p.1)).ne')

theorem kernel_continuous (u : Space A) (i : Site) (b : A) :
    Continuous (fun x => (kernel w u i x).mass b) :=
  (joint_kernel w i b).comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 500000 in
theorem joint_resample (a : A) (S : Finset Site) {f : (Site → A) → ℝ} (hf : Continuous f) :
    Continuous (fun p : Space A × (Site → A) => resample (kernel w p.1) a S f p.2) := by
  have hw (y : ↥S → A) : Continuous (fun x => overwrite S x y) := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ S
    · simp only [overwrite,dite_eq_left hj]
      exact continuous_const
    simp only [overwrite,dite_eq_right hj]
    exact continuous_apply j
  have he : Continuous (fun p : Space A × (Site → A) => entry (kernel w p.1) S p.2) := by
    apply continuous_pi
    rintro ⟨i,y,b⟩
    change Continuous (fun p : Space A × (Site → A) =>
      (kernel w p.1 i.val (overwrite S p.2 y)).mass b)
    have hp : Continuous (fun p : Space A × (Site → A) => (p.1,overwrite S p.2 y)) :=
      continuous_fst.prodMk ((hw y).comp continuous_snd)
    exact (joint_kernel w i.val b).comp hp
  change Continuous (fun p : Space A × (Site → A) =>
    ∑ y, (region (kernel w p.1) S p.2 (fun _ => a)).mass y * f (overwrite S p.2 y))
  refine continuous_finsetSum _ fun y _ => Continuous.mul ?_ (hf.comp ((hw y).comp continuous_snd))
  change Continuous (fun p : Space A × (Site → A) =>
    Brook.mass (entry (kernel w p.1) S p.2) (fun _ => a) y)
  exact continuous_iff_continuousAt.mpr fun p =>
    ((entry_positive (kernel w p.1) S p.2).mass_analytic (fun _ => a) y).continuousAt.comp
      (f := fun q : Space A × (Site → A) => entry (kernel w q.1) S q.2) he.continuousAt

end UniqueCFT.Report.Null
end
