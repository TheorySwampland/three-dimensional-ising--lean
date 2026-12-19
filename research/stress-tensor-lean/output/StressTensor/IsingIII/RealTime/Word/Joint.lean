module

public import StressTensor.IsingIII.RealTime.Word.Vector
public import StressTensor.IsingIII.RealTime.Test

/-! Graph limits with all test functions and all spacetime gaps varying
at once. The displacement variables may approach any face of the tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2}

variable {ι : Type*} {l : Filter ι}

namespace PointMatrix

variable (A : PointMatrix R) {x y : GNS.space R}

theorem field_sub (f : 𝓢(Point 2, ℂ)) (hx : Smooth R x) (hy : Smooth R y) :
    A.field f (x-y) = A.field f x - A.field f y := by
  rw [eq_sub_iff_add_eq, ← A.field_add f (show Smooth R (x - y) from
    (domain R).sub_mem hx hy) hy, sub_add_cancel]

/-- Joint continuity of a single letter from graph order k+3 to order k. -/
theorem tendsto_graph {u : ι → 𝓢(Point 2, ℂ)} {f : 𝓢(Point 2, ℂ)} {v : ι → GNS.space R}
    (hu : Tendsto u l (𝓝 f)) (hx : Smooth R x) (hs : ∀ᶠ i in l, Smooth R (v i)) (k : ℕ)
    (hv : Tendsto (fun i => Tube.power R (k+3) (v i)) l (𝓝 (Tube.power R (k+3) x))) :
    Tendsto (fun i => Tube.power R k (A.field (u i) (v i))) l
      (𝓝 (Tube.power R k (A.field f x))) := by
  have ht : Tendsto (fun i => Tube.power R k (A.field (u i) x)) l
      (𝓝 (Tube.power R k (A.field f x))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ((A.test_tendsto hu hx k).congr' ?_)
    exact Eventually.of_forall fun i =>
      congrArg norm (Band.power_sub (A.smooth _ hx) (A.smooth _ hx) k)
  have hc := (((Oscillation.continuous_testSize (F := ℂ) (k+5)).tendsto f).comp hu).const_mul
    (A.constant k)
  have hb := hc.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  rw [mul_zero] at hb
  have hd : Tendsto (fun i => Tube.power R k (A.field (u i) (v i)) -
      Tube.power R k (A.field (u i) x)) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb)
    filter_upwards [hs] with i hi
    have h := A.loss (u i) (show Smooth R (v i - x) from (domain R).sub_mem hi hx) k
    rw [A.field_sub _ hi hx, graphNorm, graphNorm,
      Band.power_sub (A.smooth _ hi) (A.smooth _ hx), Band.power_sub hi hx] at h
    exact h
  simpa only [sub_add_cancel, zero_add] using hd.add ht

end PointMatrix

namespace Word

variable {n : ℕ} (P : Fin n → PointMatrix R) {f : Fin n → 𝓢(Point 2, ℂ)}
    {z : Fin n → Tube.PointC} {u : ι → Fin n → 𝓢(Point 2, ℂ)} {w : ι → Fin n → Tube.PointC}

/-- Convergence in the entire smooth domain, including on null faces. -/
theorem joint (hz : ∀ j, z j ∈ Tube.closed) (hu : Tendsto u l (𝓝 f))
    (hw : Tendsto w l (𝓝 z)) (hc : ∀ᶠ i in l, ∀ j, w i j ∈ Tube.closed) (k : ℕ) :
    Tendsto (fun i => Tube.power R k (vector P (u i) (w i))) l
      (𝓝 (Tube.power R k (vector P f z))) := by
  induction n generalizing k with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    have hzt : ∀ j, Fin.tail z j ∈ Tube.closed := fun j => hz j.succ
    have hct : ∀ᶠ i in l, ∀ j, Fin.tail (w i) j ∈ Tube.closed :=
      hc.mono fun i hi j => hi j.succ
    have hut : Tendsto (fun i => Fin.tail (u i)) l (𝓝 (Fin.tail f)) :=
      tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hu j.succ
    have hwt : Tendsto (fun i => Fin.tail (w i)) l (𝓝 (Fin.tail z)) :=
      tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hw j.succ
    have hs := smooth (Fin.tail P) (Fin.tail f) hzt
    have hst := hct.mono fun i hi => smooth (Fin.tail P) (Fin.tail (u i)) hi
    exact (P 0).tendsto_graph (tendsto_pi_nhds.mp hu 0) (Tube.smooth_Z R (hz 0) hs)
      (hc.mono fun i hi => Tube.smooth_Z R (hi 0)
        (smooth (Fin.tail P) (Fin.tail (u i)) (z := Fin.tail (w i)) (fun j => hi j.succ))) k
      (Tube.tendsto_power_apply R (hz 0) (tendsto_pi_nhds.mp hw 0)
        (hc.mono fun _ hi => hi 0) hs hst (k+3) (ih (Fin.tail P) hzt hut hwt hct (k+3)))

theorem joint_distance (hz : ∀ j, z j ∈ Tube.closed) (hu : Tendsto u l (𝓝 f))
    (hw : Tendsto w l (𝓝 z)) (hc : ∀ᶠ i in l, ∀ j, w i j ∈ Tube.closed) (k : ℕ) :
    Tendsto (fun i => graphNorm k (vector P (u i) (w i) - vector P f z)) l (𝓝 0) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (joint P hz hu hw hc k)).congr' ?_
  filter_upwards [hc] with i hi
  exact congrArg norm (Band.power_sub (smooth P (u i) hi) (smooth P f hz) k).symm

theorem joint_scalar (hz : ∀ j, z j ∈ Tube.closed) (hu : Tendsto u l (𝓝 f))
    (hw : Tendsto w l (𝓝 z)) (hc : ∀ᶠ i in l, ∀ j, w i j ∈ Tube.closed) :
    Tendsto (fun i => scalar P (u i) (w i)) l (𝓝 (scalar P f z)) :=
  ((innerSL ℂ (GNS.vacuum R)).continuous.tendsto _).comp (joint P hz hu hw hc 0)

theorem continuous_test (hz : ∀ j, z j ∈ Tube.closed) (k : ℕ) :
    Continuous (fun g => Tube.power R k (vector P g z)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    joint P hz tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ => hz) k

theorem continuous_tube (f : Fin n → 𝓢(Point 2, ℂ)) (k : ℕ) :
    ContinuousOn (fun w => Tube.power R k (vector P f w)) {w | ∀ j, w j ∈ Tube.closed} :=
  fun _ hz => joint P hz tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    self_mem_nhdsWithin k

theorem boundary (f : Fin n → 𝓢(Point 2, ℂ)) (a : Fin n → Point 2) (k : ℕ) :
    Tendsto (fun w => Tube.power R k (vector P f w))
      (𝓝[{w | ∀ j, w j ∈ Tube.closed}] (fun j => Tube.realPoint (a j)))
      (𝓝 (Tube.power R k (vector P f (fun j => Tube.realPoint (a j))))) :=
  (continuous_tube P f k _ (fun j => Tube.real_closed (a j))).tendsto

theorem boundary_distance (f : Fin n → 𝓢(Point 2, ℂ)) (a : Fin n → Point 2) (k : ℕ) :
    Tendsto (fun w => graphNorm k (vector P f w -
      vector P f (fun j => Tube.realPoint (a j))))
      (𝓝[{w | ∀ j, w j ∈ Tube.closed}] (fun j => Tube.realPoint (a j))) (𝓝 0) :=
  joint_distance P (fun j => Tube.real_closed (a j)) tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin k

end Word
end StressTensor.IsingIII.RealTime
end
