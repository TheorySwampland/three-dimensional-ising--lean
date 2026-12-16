module

public import UniqueCFT.Analysis.Rigidity.Chain.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An infimum over corrected integrals between a zero and the
chosen point for the radius-independent edge cost. Appending the edge back to the origin gives a common lower
bound. Appending in either direction yields the primitive estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.RadiusBound

open Set Filter Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {C : ℝ} {σ : ℝ → ℝ} {x y : E}

private def prices (S : Set E) (v : E → ℝ) (ω : Form E) (C : ℝ) (σ : ℝ → ℝ)
    (x : E) : Set ℝ :=
  {r | ∃ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) ∧ v (p 0) = 0 ∧ p n = x ∧
    r = ∑ i ∈ Finset.range n, (edge ω (p i) (p (i+1)) + C * radiusCost v σ (p i) (p (i+1)))}

private theorem zero_mem (hx : x ∈ S) (hv : v x = 0) :
    0 ∈ prices S v ω C σ x :=
  ⟨0,fun _ => x,fun _ _ => hx,hv,rfl,by simp⟩

private theorem append {r : ℝ} (hr : r ∈ prices S v ω C σ x) (hy : y ∈ S) :
    r + (edge ω x y + C * radiusCost v σ x y) ∈ prices S v ω C σ y := by
  obtain ⟨n,p,hp,h₀,rfl,rfl⟩ := hr
  let q := fun i : ℕ => if i ≤ n then p i else y
  have he (i) (hi : i ≤ n) : q i = p i := ite_eq_left hi
  have hn : q (n+1) = y := ite_eq_right (Nat.not_succ_le_self _)
  refine ⟨n+1,q,?_,by rw [he 0 (Nat.zero_le _)]; exact h₀,hn,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with h|h
    · rwa [h,hn]
    rw [he i (Nat.le_of_lt_succ h)]
    exact hp i (Nat.le_of_lt_succ h)
  rw [Finset.sum_range_succ,hn,he n le_rfl]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  rw [he i hi'.le,he (i+1) hi']

private theorem nonneg_price (h : RadiusBound S v ω C σ) (hx : v x = 0)
    {r : ℝ} (hr : r ∈ prices S v ω C σ x) : 0 ≤ r := by
  obtain ⟨n,p,hp,h₀,rfl,rfl⟩ := hr
  have hu := (abs_le.mp (h n p hp h₀ hx)).1
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact neg_le_iff_add_nonneg.mp hu

private theorem bounded (h : RadiusBound S v ω C σ) (hz : 0 ∈ S) (hv : v 0 = 0) (x : E) :
    BddBelow (prices S v ω C σ x) := by
  refine ⟨-(edge ω x 0 + C * radiusCost v σ x 0),fun r hr => ?_⟩
  exact neg_le_iff_add_nonneg.mpr (nonneg_price h hv (append hr hz))

private theorem prices_ne (hz : 0 ∈ S) (hv : v 0 = 0) (hx : x ∈ S) :
    (prices S v ω C σ x).Nonempty :=
  ⟨_,append (zero_mem hz hv) hx⟩

private theorem edge_upper (h : RadiusBound S v ω C σ) (hz : 0 ∈ S) (hv : v 0 = 0)
    (hx : x ∈ S) (hy : y ∈ S) :
    sInf (prices S v ω C σ y) - sInf (prices S v ω C σ x) - edge ω x y ≤ C * radiusCost v σ x y := by
  have hh : sInf (prices S v ω C σ y) - (edge ω x y + C * radiusCost v σ x y) ≤
      sInf (prices S v ω C σ x) :=
    le_csInf (prices_ne hz hv hx) fun _ hr =>
      sub_le_iff_le_add.mpr (csInf_le (bounded h hz hv y) (append hr hy))
  linarith only [hh]

theorem primitive (h : RadiusBound S v ω C σ) (hc : 0 ≤ C) (hz : 0 ∈ S)
    (hv : v 0 = 0) (ht : Tendsto σ (𝓝 0) (𝓝 0)) :
    ∃ H : E → ℝ, WeakPrimitive S v ω H C := by
  refine ⟨fun x => sInf (prices S v ω C σ x),hc,?_,?_⟩
  · intro x hx hvx
    exact le_antisymm (csInf_le (bounded h hz hv x) (zero_mem hx hvx))
      (le_csInf (prices_ne hz hv hx) fun _ hr => nonneg_price h hvx hr)
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (ht.eventually_le_const hε)
  refine ⟨δ/2,half_pos hδ,fun x hx y hy hxy => ?_⟩
  have hσ : σ ‖y-x‖ ≤ ε := he (by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_norm]
    exact hxy.trans_lt (half_lt_self hδ))
  have hu := edge_upper h hz hv hx hy
  have hl := edge_upper h hz hv hy hx
  have hk : radiusCost v σ y x = radiusCost v σ x y := by
    rw [radiusCost,radiusCost,norm_sub_rev x y,add_comm (v y)]
  rw [edge_swap ω x y,hk] at hl
  refine (abs_le.mpr ⟨?_,hu⟩).trans ?_
  · linarith only [hl]
  rw [radiusCost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hσ _) (by positivity)) (norm_nonneg _)

end UniqueCFT.Rigidity.Chain.RadiusBound
end
