module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Local chord control on a convex set suffices. A finite net on
a compact set can be chosen with a common bound on the multiplicity
of its doubled balls. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k m r : ℝ} {U : E → E} {S : Set E}

theorem Increment.of_short (hs : Convex ℝ S) (hr : 0 < r)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ r → Increment k m x y (U x) (U y)) :
    ∀ x ∈ S, ∀ y ∈ S, Increment k m x y (U x) (U y) := by
  have hi (n : ℕ) : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ 2^n*r → Increment k m x y (U x) (U y) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using h
    | succ n ih =>
      intro x hx y hy hd
      let z := (1/2:ℝ) • x+(1/2:ℝ) • y
      have hz : z ∈ S := hs hx hy (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
      have hx' : ‖z-x‖ = (1/2:ℝ)*‖y-x‖ := by
        rw [show z-x = (1/2:ℝ) • (y-x) by unfold z; module,norm_smul_of_nonneg (by norm_num)]
      have hy' : ‖y-z‖ = (1/2:ℝ)*‖y-x‖ := by
        rw [show y-z = (1/2:ℝ) • (y-x) by unfold z; module,norm_smul_of_nonneg (by norm_num)]
      rw [pow_succ] at hd
      have h₁ := ih x hx z hz (by linarith only [hx',hd])
      have h₂ := ih z hz y hy (by linarith only [hy',hd])
      unfold Increment at h₁ h₂ ⊢
      rw [show U y-U x-k • (y-x) =
        U y-U z-k • (y-z)+(U z-U x-k • (z-x)) by module]
      exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by rw [hx',hy']; ring))
  intro x hx y hy
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖y-x‖/r) (by norm_num : (1:ℝ)<2)
  exact hi n x hx y hy ((div_lt_iff₀ hr).mp hn).le

namespace Pass

theorem local_net (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] :
    ∃ N : ℕ, ∀ r > (0:ℝ), ∀ S : Set E, IsCompact S →
      ∃ t : Finset E, (t : Set E) ⊆ S ∧ PackingBound r N t ∧
        ∀ x ∈ S, ∃ z ∈ t, ‖x-z‖ ≤ r := by
  obtain ⟨N,hN⟩ := Net.packing E 4
  refine ⟨N,?_⟩
  intro r hr S hS
  obtain ⟨s,hs,hf,hc⟩ := hS.finite_cover_balls (half_pos hr)
  obtain ⟨t,ht,ha,hn⟩ := Net.thin hf.toFinset (half_pos hr)
  refine ⟨t,fun _ hx => hs (hf.mem_toFinset.mp (ht hx)),?_,?_⟩
  · intro x
    refine hN (r/2) (half_pos hr) x _ (fun a hb b hd =>
      ha a (Finset.mem_filter.mp hb).1 b (Finset.mem_filter.mp hd).1) ?_
    intro z hz
    rw [norm_sub_rev]
    linarith only [(Finset.mem_filter.mp hz).2]
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hc hx)
  obtain ⟨hy',hd⟩ := mem_iUnion.mp hy
  obtain ⟨z,hz,he⟩ := hn y (hf.mem_toFinset.mpr hy')
  refine ⟨_,hz,(norm_sub_le_norm_sub_add_norm_sub x y z).trans ?_⟩
  simpa only [add_halves] using add_le_add
    ((dist_eq_norm x y).symm.trans_le (mem_ball.mp hd).le) he

end Pass
end UniqueCFT.Rigidity.Velocity
end
