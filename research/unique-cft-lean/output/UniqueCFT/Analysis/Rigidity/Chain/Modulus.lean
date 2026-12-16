module

public import UniqueCFT.Analysis.Rigidity.Chain.Scale
import Mathlib.Tactic.Linarith

/-! A common increasing modulus controls first-order remainders
on any compact convex patch. At negative arguments the supremum
is zero, so convergence at the origin is two-sided. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Filter Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {S : Set E}

theorem uniform_modulus {A : E → F} (hc : IsCompact S) (hA : ContinuousOn A S) :
    ∃ σ, Modulus σ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖A y-A x‖ ≤ σ ‖y-x‖ := by
  let V (t : ℝ) := {z : ℝ | z = 0 ∨ ∃ x ∈ S, ∃ y ∈ S, ‖y-x‖ ≤ t ∧ z = ‖A y-A x‖}
  have hv (t) : (V t).Nonempty := ⟨0,Or.inl rfl⟩
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hA
  have hb (t) : BddAbove (V t) := by
    refine ⟨max 0 (B+B),?_⟩
    rintro _ (rfl|⟨x,hx,y,hy,_,rfl⟩)
    · exact le_max_left _ _
    exact ((norm_sub_le _ _).trans (add_le_add (hB y hy) (hB x hx))).trans (le_max_right _ _)
  let σ := fun t => sSup (V t)
  have hσ (t) : 0 ≤ σ t := le_csSup (hb t) (show 0 ∈ V t from Or.inl rfl)
  refine ⟨σ,⟨hσ,?_,?_⟩,fun x hx y hy => le_csSup (hb _)
    (Or.inr ⟨x,hx,y,hy,le_rfl,rfl⟩)⟩
  · intro t u htu
    refine csSup_le (hv t) fun z hz => le_csSup (hb u) ?_
    rcases hz with hz|⟨x,hx,y,hy,ht,rfl⟩
    · exact Or.inl hz
    exact Or.inr ⟨x,hx,y,hy,ht.trans htu,rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hA) (ε/2) (half_pos hε)
  filter_upwards [gt_mem_nhds hδ] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hσ t)]
  refine lt_of_le_of_lt (csSup_le (hv t) ?_) (half_lt_self hε)
  rintro _ (rfl|⟨x,hx,y,hy,hxy,rfl⟩)
  · exact (half_pos hε).le
  rw [← dist_eq_norm]
  exact (hu y hy x hx (by rw [dist_eq_norm]; exact hxy.trans_lt ht)).le

variable [NormedSpace ℝ E] {ω : Form E} {A : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem taylor_modulus (hs : Convex ℝ S) (hc : IsCompact S)
    (hd : ∀ x ∈ S, HasFDerivAt ω (A x) x) (hA : ContinuousOn A S) :
    ∃ σ, Modulus σ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖ω y-ω x-A x (y-x)‖ ≤ σ ‖y-x‖*‖y-x‖ := by
  obtain ⟨σ,hσ,hu⟩ := uniform_modulus (A := A) hc hA
  refine ⟨σ,hσ,fun x hx y hy => ?_⟩
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := ω) (f' := A) (φ := A x)
    (s := S ∩ closedBall x ‖y-x‖) (fun a ha => (hd _ ha.1).hasFDerivWithinAt) ?_
    (hs.inter (convex_closedBall _ _)) ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
    ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
  intro a ha
  exact (hu x hx a ha.1).trans (hσ.mono (by rw [← dist_eq_norm]; exact mem_closedBall.mp ha.2))

end UniqueCFT.Rigidity.Chain
end
