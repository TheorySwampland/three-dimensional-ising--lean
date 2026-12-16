module

public import UniqueCFT.Selection.RepeatedDrop
import Mathlib.Tactic.Linarith

/-! Both limiting endpoints of an extreme descent admit descents
in arbitrarily small neighborhoods. A gain forced by the first
departure must have been paid for before it. A gain on the last
approach must be paid for after it. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology Classical

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G U : Set X} {x y : X}
    {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

namespace DescentPath

variable (P : DescentPath Y M T L e U x y)

theorem next_time : Tendsto P.q atTop atTop :=
  tendsto_atTop_mono' atTop (P.inside.mono fun _ h => h.1.order) P.time

include P

theorem left_mem (hp : PotentialControl M T L e) (hg : PassageGain Y M T)
    (hx : x ∈ G) (hne : x ≠ y) :
    x ∈ descentSet Y G M T := by
  refine ⟨hx,fun R hR => ?_⟩
  let r := min R (dist y x/2)
  have hr : 0 < r := lt_min hR (half_pos (dist_pos.mpr hne.symm))
  have hr' : r < dist y x := (min_le_right _ _).trans_lt (half_lt_self (dist_pos.mpr hne.symm))
  obtain ⟨δ,hδ,hh⟩ := hg (r/2) (half_pos hr)
  have he : Tendsto (fun j => 6*(L j:ℝ)*e j) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using hp.small.const_mul 6
  refine ⟨δ/2,half_pos hδ,?_⟩
  apply P.late.frequently
  apply Eventually.frequently
  filter_upwards [P.inside,P.late.eventually hh,
    P.late.eventually (he.eventually_le_const (half_pos hδ)),
    Metric.tendsto_nhds.mp P.left (r/2) (half_pos hr),
    (P.right.dist (tendsto_const_nhds (x := x))).eventually_const_le hr']
    with j hj hgain herr h₁ h₂
  have hT := (Nat.le_add_right _ _).trans hj.1.late
  obtain ⟨m,hm,hq,hf,hs⟩ := exit_right hj.1.order (h₁.trans (half_lt_self hr)) h₂
  have hsep : r/2 ≤ dist (Y (P.p j)) (Y (m+1:ℕ)) := by
    have h := dist_triangle (Y (m+1:ℕ)) (Y (P.p j)) x
    rw [dist_comm (Y (m+1:ℕ)) (Y (P.p j))] at h
    linarith only [h,hf,h₁]
  obtain ⟨n,hn,hn',hn''⟩ := hgain _ _ hT (Nat.le_succ_of_le hm) hsep
  refine ⟨P.p j,n,hT,hn,?_,fun l hl => ?_⟩
  · have hl := hj.1.ceiling (n+1) ⟨Nat.le_succ_of_le hn,by omega⟩
    linarith only [hl,hn'',herr]
  exact (hs l hl.1 (hl.2.trans (Nat.le_of_lt_succ hn'))).trans_le (min_le_left _ _)

theorem right_mem (hp : PotentialControl M T L e) (hg : PassageGain Y M T)
    (hy : y ∈ G) (hne : x ≠ y) :
    y ∈ descentSet Y G M T := by
  refine ⟨hy,fun R hR => ?_⟩
  let r := min R (dist x y/2)
  have hr : 0 < r := lt_min hR (half_pos (dist_pos.mpr hne))
  have hr' : r < dist x y := (min_le_right _ _).trans_lt (half_lt_self (dist_pos.mpr hne))
  obtain ⟨δ,hδ,hh⟩ := hg (r/2) (half_pos hr)
  have he : Tendsto (fun j => 6*(L j:ℝ)*e j) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using hp.small.const_mul 6
  refine ⟨δ/2,half_pos hδ,?_⟩
  apply P.late.frequently
  apply Eventually.frequently
  filter_upwards [P.inside,P.late.eventually hh,
    P.late.eventually (he.eventually_le_const (half_pos hδ)),
    (P.left.dist (tendsto_const_nhds (x := y))).eventually_const_le hr',
    Metric.tendsto_nhds.mp P.right (r/2) (half_pos hr)] with j hj hgain herr h₁ h₂
  obtain ⟨m,hm,hq,hf,hs⟩ := exit_left hj.1.order h₁ (h₂.trans (half_lt_self hr))
  have hT := ((Nat.le_add_right _ _).trans hj.1.late).trans hm
  have hsep : r/2 ≤ dist (Y m) (Y (P.q j)) := by
    have h := dist_triangle (Y m) (Y (P.q j)) y
    linarith only [h,hf,h₂]
  obtain ⟨n,hn,hn',hn''⟩ := hgain _ _ hT hq.le hsep
  refine ⟨n+1,P.q j,Nat.le_succ_of_le (hT.trans hn),hn',?_,fun l hl => ?_⟩
  · have hl := hj.1.floor n ⟨hm.trans hn,hn'.le⟩
    linarith only [hl,hn'',herr]
  exact (hs l ((Nat.succ_le_succ hn).trans hl.1) hl.2).trans_le (min_le_left _ _)

end DescentPath

theorem RepeatedDrop.incompatible (h : RepeatedDrop Y M T U)
    (hp : PotentialControl M T L e) (hT : Tendsto T atTop atTop) (hc : CompactTail Y)
    (hs : StableOn Y G) (hr : RecognizesEndpoints Y G M T L)
    (hv : EndpointDifference Y M T L) (hg : PassageGain Y M T)
    (hl : HereditaryRigidity Y G) : False := by
  let A := descentSet Y G M T
  have hA : A ⊆ G := fun _ hz => hz.1
  have hne : A.Nonempty := by
    obtain ⟨x,hx,_,_,hxy,⟨P⟩⟩ := h.path hp hT hc hs hr hv
    exact ⟨x,P.left_mem hp hg hx hxy⟩
  obtain ⟨z,hz,r,hR,hrig⟩ := hl.discrete hs hA hne
  obtain ⟨x,hx,y,hy,hxy,⟨P⟩⟩ := (hz.2 r hR).path hp hT hc hs hr hv
  apply hxy
  refine hrig P.p P.q x y (P.left_mem hp hg hx hxy) (P.right_mem hp hg hy hxy)
    P.time ?_ P.left P.right
  filter_upwards [P.inside] with j hj
  exact ⟨hj.1.order,fun n hn hn' => (mem_ball.mp (hj.2 n ⟨hn,hn'⟩)).not_ge⟩

end UniqueCFT.Selection
