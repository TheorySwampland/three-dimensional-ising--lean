module

public import UniqueCFT.Analysis.Rigidity.SupportLift
public import UniqueCFT.Analysis.Rigidity.NormalJet
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Nat.Find

/-! On a least-dimensional supporting chart, choose the first normal
derivative seen arbitrarily close to the base point. Every lower
normal derivative vanishes on a common relatively open plane, even
though no regularity of the original set is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {u x : E} {r : ℝ}

theorem analytic_diagonal [CompleteSpace E] (hf : AnalyticAt ℝ f x) (n : ℕ) (u : E) :
    AnalyticAt ℝ (fun z => diagonal f n z u) x := by
  have he : AnalyticOnNhd ℝ f {x} := by
    intro z hz
    rwa [mem_singleton_iff.mp hz]
  let L := (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] E)).flipMultilinear (fun _ => u)
  exact (L.analyticAt _).comp (he.iteratedFDeriv n x (mem_singleton x))

theorem diagonal_zero_segment [CompleteSpace E] (hf : AnalyticOnNhd ℝ f (ball (0:E) r))
    (hx : x ∈ ball (0:E) r) (hy : x+u ∈ ball (0:E) r)
    (hz : ∀ k, diagonal f k x u = 0) : f (x+u) = 0 := by
  have hp : AnalyticOnNhd ℝ (fun t : ℝ => f (x+t • u)) (Icc 0 1) := by
    intro t ht
    have ht' := (convex_ball (0:E) r).add_smul_sub_mem hx hy ht
    rw [add_sub_cancel_left] at ht'
    exact (hf _ ht').comp (f := fun s : ℝ => x+s • u) (x := t)
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  obtain ⟨p,s,hs⟩ := hf x hx
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have hl : (fun t : ℝ => f (x+t • u)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [ht.eventually (show ∀ᶠ y in 𝓝 (0:E), y ∈ eball 0 s from
      eball_mem_nhds _ hs.r_pos)] with t h
    have he : (fun k : ℕ => (k.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ k f x
        (fun _ => t • u)) = (fun _ => (0:E)) := by
      funext k
      change (k.factorial:ℝ)⁻¹ • diagonal f k x (t • u) = 0
      rw [diagonal_scale,hz,smul_zero,smul_zero]
    have hu := hs.hasSum_iteratedFDeriv h
    rw [he] at hu
    exact hu.unique hasSum_zero
  have h := hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) hl (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul] using h

namespace AnalyticSupport

variable [FiniteDimensional ℝ E] {A : Set E} {p : AnalyticSupport A} {P : E →L[ℝ] E}

theorem Least.on_plane (hp : p.Least) (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f (ball (0:E) r))
    (hz : ∀ᶠ z in 𝓝 p.point, z ∈ A → f (p.read z) = 0)
    (hx : x ∈ ball (0:E) r) (hm : x ∈ p.plane) : f x = 0 := by
  have hl : AnalyticOnNhd ℝ (fun t : ℝ => f (t • x)) (Icc 0 1) := by
    intro t ht
    have ht' : t • x ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right] at hx ⊢
      exact (TransverseOrder.norm_step ht _).trans_lt hx
    exact (hf _ ht').comp (f := fun s : ℝ => s • x) (x := t) (analyticAt_id.smul analyticAt_const)
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h₀ := hp.propagate (hf _ (mem_ball_self hr)) hz
  have he : (fun t : ℝ => f (t • x)) =ᶠ[𝓝 0] (fun _ => 0) :=
    (ht.eventually h₀).mono fun t h => h (p.plane.smul_mem t hm)
  have h := hl.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul] using h

def Seen (p : AnalyticSupport A) (P : E →L[ℝ] E) (f : E → E) (n : ℕ) : Prop :=
  ∃ᶠ z in 𝓝 p.point, z ∈ A ∧ ∃ u, P u = u ∧ diagonal f n (p.read z) u ≠ 0

theorem Least.unseen {n : ℕ} (hp : p.Least) (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f (ball (0:E) r)) (hn : ¬p.Seen P f n)
    (hx : x ∈ ball (0:E) r) (hm : x ∈ p.plane) (hu : P u = u) :
    diagonal f n x u = 0 := by
  refine hp.on_plane hr (f := fun y => diagonal f n y u)
    (fun y hy => analytic_diagonal (hf y hy) n u) ?_ hx hm
  unfold Seen at hn
  filter_upwards [not_frequently.mp hn] with z hz hz'
  exact not_ne_iff.mp fun h => hz ⟨hz',u,hu,h⟩

theorem Least.normal_order (hp : p.Least) (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f (ball (0:E) r))
    (hz : ∀ᶠ z in 𝓝 p.point, z ∈ A → f (p.read z) = 0)
    (hP : ∀ y, P (P y) = P y) (hV : ∀ y, y-P y ∈ p.plane) :
    (∀ᶠ y in 𝓝 (0:E), f y = 0) ∨ ∃ n > (0:ℕ), p.Seen P f n ∧
      ∀ k < n, ∀ y ∈ ball (0:E) r, y ∈ p.plane → ∀ u, P u = u → diagonal f k y u = 0 := by
  classical
  by_cases h : ∃ n, p.Seen P f n
  · right
    refine ⟨Nat.find h,?_,Nat.find_spec h,?_⟩
    · have h₀ : ¬p.Seen P f 0 := by
        intro hu
        obtain ⟨z,⟨hm,u,_,hne⟩,he⟩ := (hu.and_eventually hz).exists
        exact hne (he hm)
      exact Nat.pos_of_ne_zero (fun heq => h₀ (heq ▸ Nat.find_spec h))
    · exact fun k hk y hy hm _ hu => hp.unseen hr hf (Nat.find_min h hk) hy hm hu
  left
  have ht : Tendsto (fun y : E => y-P y) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,map_zero,sub_zero] using
      (tendsto_id (x := 𝓝 (0:E))).sub (P.continuous.tendsto 0)
  have he : ∀ᶠ y in 𝓝 (0:E), y ∈ ball (0:E) r := ball_mem_nhds _ hr
  filter_upwards [he,ht.eventually he] with y hy hy'
  have hw := diagonal_zero_segment (u := P y) hf hy' (by rwa [sub_add_cancel])
    (fun n => hp.unseen hr hf (fun hn => h ⟨n,hn⟩) hy' (hV y) (hP y))
  rwa [sub_add_cancel] at hw

end AnalyticSupport
end UniqueCFT.Rigidity
end
