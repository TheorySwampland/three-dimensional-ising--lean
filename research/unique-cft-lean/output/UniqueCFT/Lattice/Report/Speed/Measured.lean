module

public import UniqueCFT.Lattice.Report.Speed.Moving
import Mathlib.Tactic.Linarith

/-! Exact normalization by the unconditional measured second moment.
The rule is available at every sufficiently large block ratio and
stays admissible for arbitrarily many successive calibrations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Real
open Response.Block (U entries)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t n d : ℕ} {W : Allowed P s} {V : Allowed P t} {a : P.menu.A} {δ ε r : ℝ}

namespace Allowed

def secondGain (W : Allowed P s) (n : ℕ) : ℝ := (sqrt (W.second n))⁻¹

theorem log_secondGain_dist (hs : Shield ν d ε) (he : ε ≤ 1/2) (hn : 0 < n)
    (hw : 0 < W.second n) (hv : 0 < V.second n)
    (h : ∀ x, dist (W.q a x) (V.q a x) ≤ δ) :
    dist (log (W.secondGain n)) (log (V.secondGain n)) ≤
      2*ε + (buffer d n).card * δ := by
  have hm : dist (log (W.second n)) (log (V.second n)) ≤
      2*ε + (buffer d n).card * (2*δ) + 2*ε :=
    Speed.log_dist_mean (p := (entries W.copies n).law ν.val)
      (q := (entries V.copies n).law ν.val) (log_table_dist hs he hn le_rfl h)
      (f := fun x => (U n p.test P.menu.mark x)^2) (fun _ => sq_nonneg _) hw hv
  rw [Real.dist_eq,abs_le] at hm
  rw [secondGain,secondGain,log_inv,log_inv,log_sqrt hw.le,log_sqrt hv.le,Real.dist_eq,abs_le]
  constructor <;> linarith only [hm.1,hm.2]

end Allowed

def Orbit.Measured (O : Orbit P s n) : Prop :=
  ∀ k, O.gain k = (O.state k).secondGain n

namespace Protocol

structure Measured (P : Protocol ν p) (n : ℕ) where
  tolerance : ℝ
  ready : P.Ready n tolerance
  high : ℝ
  upper : 0 < high
  second : ∀ s, ∀ W : Allowed P s, 0 < W.second n
  close : ∀ s, ∀ W : Allowed P s, |W.secondGain n / W.referenceGain n - 1| ≤ tolerance
  range : ∀ s, ∀ W : Allowed P s, W.secondGain n ≤ high * n

theorem eventually_measured (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ B > (0 : ℝ), ∀ᶠ n in atTop, ∃ C : P.Measured n, C.high = B := by
  obtain ⟨δ,hδ,hd⟩ := P.eventually_ready
  obtain ⟨η,hη,_,he⟩ := P.calibration hr hf (show 0 < min δ 1 by positivity)
  obtain ⟨_,B,_,hb,hu⟩ := P.reference_bounds
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [hd, he, hu] with n hR hE hB
  have hm (s) (W : Allowed P s) : |W.secondGain n / W.referenceGain n - 1| ≤ min δ 1 := by
    have hs := W.second_nonneg n
    exact ((hE s W).2.2 _ (by linarith only [mul_nonneg hη.le hs])
      (by linarith only [mul_nonneg hη.le hs])).2
  refine ⟨⟨δ,hR,2*B,by positivity,fun s W => (hE s W).2.1,
    fun s W => (hm s W).trans (min_le_left _ _),?_⟩,rfl⟩
  intro s W
  have h := (abs_le.mp ((hm s W).trans (min_le_right _ _))).2
  have hx := (div_le_iff₀ (hR.positive s W)).mp
    (show W.secondGain n / W.referenceGain n ≤ 2 by linarith only [h])
  linarith only [hx,(hB s W).2]

namespace Measured

variable (C : P.Measured n)

include C in
theorem run (W : Allowed P s) :
    ∃ O : Orbit P s n, O.state 0 = W ∧ O.Measured :=
  C.ready.exists_run (fun _ V => V.secondGain n) C.close W

include C in
theorem gain_pos (W : Allowed P s) : 0 < W.secondGain n :=
  inv_pos.mpr (sqrt_pos.mpr (C.second s W))

theorem gain_dist (hs : Shield ν d ε) (he : ε ≤ 1/2)
    (h : ∀ x, dist (W.q a x) (V.q a x) ≤ δ) :
    dist (W.secondGain n) (V.secondGain n) ≤
      C.high * n * (2*ε + (Report.buffer d n).card * δ) :=
  Speed.dist_of_log (C.gain_pos W) (C.gain_pos V) (C.range s W) (C.range t V)
    (Allowed.log_secondGain_dist hs he C.ready.width (C.second s W) (C.second t V) h)

end Measured
end Protocol
end UniqueCFT.Report
end
