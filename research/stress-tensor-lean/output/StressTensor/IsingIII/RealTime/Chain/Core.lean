module

public import StressTensor.IsingIII.RealTime.Chain.Polynomial
public import StressTensor.IsingIII.RealTime.Tube.Regular

/-! Simultaneous energy graph approximation by the original algebraic
magnetic domain. For each finite list of powers, quotient out its closed
polynomial graph. Upper half-plane uniqueness turns real invariance into
positive heat invariance in that quotient. Heat regularization and a
diagonal choice then give one sequence for all powers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain (UpperBound vertical)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable (R : WightmanFamily 2) (n : ℕ)

/-- First n shifted energy powers on the algebraic domain. -/
def coordinates : GNS.domain R →ₗ[ℂ] (Fin n → GNS.space R) where
  toFun x i := Tube.power R i x.val
  map_add' x y := funext fun i => Tube.power_add R (polynomial_smooth R x.property)
    (polynomial_smooth R y.property) i
  map_smul' c x := funext fun i => Tube.power_smul R (polynomial_smooth R x.property) c i

private theorem power_continuation {x : GNS.space R} (hx : Smooth R x)
    {z : ℂ} (hz : 0 ≤ z.im) (k : ℕ) :
    Tube.power R k (continuation (spectrum R) z x) =
      continuation (spectrum R) z (Tube.power R k x) := by
  have h := Tube.power_Z R (Tube.time_closed hz) hx k
  rw [Tube.Z_time R hz, Tube.Z_time R hz] at h
  exact h

/-- Heat on each graph coordinate stays in the same closed linear
subspace that contains all real translates of that polynomial. -/
theorem coordinates_continuation (x : GNS.domain R) {z : ℂ} (hz : 0 ≤ z.im) :
    (fun i : Fin n => Tube.power R i (continuation (spectrum R) z x.val)) ∈
      (coordinates R n).range.topologicalClosure := by
  let S := (coordinates R n).range.topologicalClosure
  let : IsClosed (S : Set (Fin n → GNS.space R)) :=
    (coordinates R n).range.isClosed_topologicalClosure
  let Q := S.mkQL
  have hq (v : Fin n → GNS.space R) : Q v = 0 ↔ v ∈ S := Submodule.Quotient.mk_eq_zero _
  let F := fun (w : ℂ) (i : Fin n) => continuation (spectrum R) w (Tube.power R i x.val)
  have hF : UpperBound (fun w => Q (F w)) ‖coordinates R n x‖ := by
    constructor
    · apply Q.differentiable.comp_differentiableOn
      exact differentiableOn_pi.mpr fun i => (upper (spectrum R) _).hol
    · apply Q.continuous.comp_continuousOn
      exact continuousOn_pi.mpr fun i => (upper (spectrum R) _).cont
    · intro w hw
      refine (Submodule.Quotient.norm_mk_le S (F w)).trans ?_
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (continuation_contract (spectrum R) w _).trans (norm_le_pi_norm (coordinates R n x) i)
  have h0 : UpperBound (fun _ : ℂ => (0 : (Fin n → GNS.space R) ⧸ S)) 0 :=
    ⟨differentiableOn_const _, continuousOn_const, fun _ _ => (norm_zero).le⟩
  have he (w : ℂ) (hw : 0 ≤ w.im) :
      F w = fun i : Fin n => Tube.power R i (continuation (spectrum R) w x.val) :=
    funext fun i => (power_continuation R (polynomial_smooth R x.property) hw i).symm
  rw [← he z hz]
  refine (hq _).mp (hF.unique h0 (fun t => (hq _).mpr ?_) hz)
  rw [he t (by simp), continuation_real]
  exact (coordinates R n).range.le_topologicalClosure
    ⟨⟨_, polynomial_translate R t x.property⟩, rfl⟩

theorem coordinates_heat {t : ℝ} (ht : 0 < t) (x : GNS.space R) :
    (fun i : Fin n => Tube.power R i ((timeHeat R).T t x)) ∈
      (coordinates R n).range.topologicalClosure := by
  have hc : Continuous fun y : GNS.space R => fun i : Fin n =>
      Tube.power R i ((timeHeat R).T t y) :=
    continuous_pi fun i => Band.heat_power_continuous (spectrum R) ht i
  refine (GNS.dense_domain R).induction (P := fun y =>
    (fun i : Fin n => Tube.power R i ((timeHeat R).T t y)) ∈
      (coordinates R n).range.topologicalClosure) ?_
        ((coordinates R n).range.isClosed_topologicalClosure.preimage hc) x
  intro y hy
  exact coordinates_continuation R n ⟨_, hy⟩ (z := vertical t) (by simpa using ht.le)

theorem coordinates_mem {x : GNS.space R} (hx : Smooth R x) :
    (fun i : Fin n => Tube.power R i x) ∈ (coordinates R n).range.topologicalClosure := by
  refine (coordinates R n).range.isClosed_topologicalClosure.mem_of_tendsto
    (f := fun t : ℝ => fun i : Fin n => Tube.power R i ((timeHeat R).T t x))
    (tendsto_pi_nhds.mpr fun i => Band.heat_power_tendsto (spectrum R) hx i) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact coordinates_heat R n ht x

/-- A single sequence of finite linear combinations of the original
magnetic words approximates all shifted-generator powers. -/
theorem word_core : Band.GraphCore (evolution R) (GNS.domain R : Set (GNS.space R)) := by
  intro x hx
  have hp (m : ℕ) : ∃ v : GNS.domain R,
      ‖coordinates R m v - (fun i : Fin m => Tube.power R i x)‖ < 1 / ((m : ℝ) + 1) := by
    have hc : (fun i : Fin m => Tube.power R i x) ∈
        closure ((coordinates R m).range : Set (Fin m → GNS.space R)) := coordinates_mem R m hx
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hc (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨v, by rwa [dist_comm, dist_eq_norm] at hv⟩
  choose v hv using hp
  refine ⟨fun m => (v m).val, fun m => ⟨(v m).property, polynomial_smooth R (v m).property⟩,
    fun k => ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop k] with m hm
  exact (norm_le_pi_norm (coordinates R m (v m) -
    (fun i : Fin m => Tube.power R i x)) ⟨k, hm⟩).trans (hv m).le

end StressTensor.IsingIII.RealTime.Chain
end
