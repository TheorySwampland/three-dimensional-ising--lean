module

public import UniqueCFT.Lattice.Report.Response.Principal
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.SelectionGibbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The leading term determines the normalized remote-spin limit in
every direction. This upgrades a common cluster value to a genuine limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Transfer (shell mem_shell)
open scoped Topology

variable {ν : CriticalState} {L : Functional} {b r R : ℕ} {C ζ K : ℝ}
    {y : Site} {S : Finset Site} {F : SpinConfiguration → ℝ}

theorem central_prediction (ν : CriticalState) (hR : 0 < R) (hy : R ≤ latticeRadius y) :
    central ν (prediction ν R y) = spinCorrelation ν y := by
  have hs : ∀ i ∈ ({0} : Finset Site), latticeRadius i < R := fun i hi => by
    rw [Finset.mem_singleton.mp hi,latticeRadius_eq_zero.mpr rfl]
    exact hR
  have h := prediction_outer ν hy hs (spin_local 0)
  rw [spinCov,prediction_mean,mul_zero,sub_zero,ν.correlate,sub_zero] at h
  exact h

theorem Principal.ratio_estimate (h : Principal ν L b C ζ) (hc : 0 < C)
    (hr : 0 < r) (hR : b*r ≤ R) (hlt : r < R) (hy : R ≤ latticeRadius y)
    (hf : SpinLocal (box r) F) (hj : size ν (prediction ν R y) ≤ K / arm ν R * spinCorrelation ν y) :
    |ratio ν y F - L F| ≤ C * K * ((r : ℝ) / R)^ζ / arm ν r * size ν F := by
  have he := h r R hr hR (shell 0 R) (fun i hi => by
    rw [mem_shell,sub_zero] at hi
    exact hi.ge) F _ hf (prediction_local ν R y)
  rw [prediction_outer ν hy (fun i hi =>
    (mem_box_iff_latticeRadius_le.mp hi).trans_lt hlt) hf,
    central_prediction ν (hr.trans hlt) hy] at he
  have hp := correlation_pos ν y
  have hu := arm_pos ν r
  have hv := arm_pos ν R
  have hsize := size_nonneg ν F
  rw [ratio, div_sub' hp.ne', mul_comm (spinCorrelation ν y) (L F), abs_div,
    abs_of_pos hp, div_le_iff₀ hp]
  apply he.trans
  refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq ?_
  field_simp

/-- The limit is independent of the location and direction of the distant
spin, even if no scaling limit has yet been fixed. -/
theorem Principal.tendsto (h : Principal ν L b C ζ) (hb : 2 ≤ b) (hc : 0 < C)
    (hζ : 0 < ζ) (hf : SpinLocal S F) {ι : Type*} {l : Filter ι} {z : ι → Site}
    (hz : Tendsto (fun i => latticeRadius (z i)) l atTop) :
    Tendsto (fun i => ratio ν (z i) F) l (𝓝 (L F)) := by
  obtain ⟨m,K,_,_,ho⟩ := exists_outer_bound ν
  obtain ⟨n,hS,hn⟩ := ((eventually_subset_box S).and (eventually_gt_atTop 0)).exists
  have ht : Tendsto (fun R : ℕ => (n : ℝ) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun R : ℕ => C * K * ((n : ℝ)/R)^ζ / arm ν n * size ν F)
      atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hζ.ne',mul_zero,zero_div,zero_mul] using
      (((ht.rpow_const (p := ζ) (Or.inr hζ.le)).const_mul (C*K)).div_const (arm ν n)).mul_const
        (size ν F)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R,hR,hs⟩ := ((eventually_ge_atTop (b*n)).and (hu.eventually_lt_const hε)).exists
  have hlt : n < R := lt_of_lt_of_le (by omega : n < 2*n)
    ((Nat.mul_le_mul_right _ hb).trans hR)
  filter_upwards [hz.eventually (eventually_ge_atTop R),
    hz.eventually (eventually_ge_atTop (m*R+m*1))] with i hi hj
  rw [Real.dist_eq]
  exact (h.ratio_estimate hc hn hR hlt hi (hf.mono hS) (ho R (hn.trans hlt) _ hj)).trans_lt hs

theorem Magnetic.tendsto (hL : Magnetic ν L K) (hd : SignedDeterminant ν)
    (hf : SpinLocal S F) {ι : Type*} {l : Filter ι} {z : ι → Site}
    (hz : Tendsto (fun i => latticeRadius (z i)) l atTop) :
    Tendsto (fun i => ratio ν (z i) F) l (𝓝 (L F)) := by
  obtain ⟨b,C,ζ,hb,hc,hζ,h⟩ := hL.principal hd
  exact h.tendsto hb hc hζ hf hz

theorem Magnetic.unique {L' : Functional} {K' : ℝ} (hL : Magnetic ν L K)
    (hd : SignedDeterminant ν) (hL' : Magnetic ν L' K') (hf : SpinLocal S F) :
    L F = L' F := by
  obtain ⟨u,hu,h⟩ := hL'.cluster
  exact tendsto_nhds_unique (hL.tendsto hd hf (z := id) hu) (h S F hf)

end UniqueCFT.Report.Response
end
