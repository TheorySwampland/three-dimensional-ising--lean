module

public import UniqueCFT.Analysis.Rigidity.Velocity.RateBlend
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleCandidates
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! One velocity at the center and one decreasing function of log
radius fit all concentric balls. The passage from pairs of intervals
to a common profile costs at most one further tolerance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε R r k l : ℝ} {x y u : E}

theorem Fitted.change_rate (h : Fitted F C ε r x y (u,k)) (hy : y ∈ closedBall x r)
    (hl : |l-k| ≤ ε) : Fitted F C (2*ε) r x y (u,l) := by
  obtain ⟨w,hw,hd,he⟩ := h
  refine ⟨w,hw,hd,?_⟩
  change ‖w-u+l • (y-x)‖ ≤ _
  change ‖w-u+k • (y-x)‖ ≤ _ at he
  have hn : ‖y-x‖ ≤ r := by rwa [← dist_eq_norm]
  rw [show w-u+l • (y-x) = w-u+k • (y-x)+(l-k) • (y-x) by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [he,mul_le_mul hl hn (norm_nonneg _) ((abs_nonneg _).trans hl)]

def Profile (F : E → ℝ) (C ε R : ℝ) (x u : E) (b : ℝ → ℝ) : Prop :=
  Motion F C x u ∧ Blend b C ε ∧
    ∀ r ∈ Ioc (0:ℝ) R, b (Real.log r) ∈ candidates F C (2*ε) r x u

theorem Profile.fitted {b : ℝ → ℝ} (h : Profile F C ε R x u b)
    (hr : r ∈ Ioc (0:ℝ) R) (hy : y ∈ closedBall x r) :
    Fitted F C (2*ε) r x y (u,b (Real.log r)) := (h.2.2 r hr).2 y hy

theorem Profile.at_point {b : ℝ → ℝ} (h : Profile F C ε R x u b)
    (hz : F 0 = 0) (hy : y ∈ closedBall x R) :
    ∃ w, Motion F C y w ∧ Motion F C (y-x) (w-u) ∧
      ‖w-u+b (Real.log ‖y-x‖) • (y-x)‖ ≤ 2*ε*‖y-x‖ := by
  rcases (norm_nonneg (y-x)).eq_or_lt with he|he
  · have ht : y = x := sub_eq_zero.mp (norm_eq_zero.mp he.symm)
    subst y
    refine ⟨u,h.1,?_,?_⟩
    · rw [sub_self,sub_self]
      exact ⟨by simp,by simp,by simp [hz]⟩
    simp
  have hu : ‖y-x‖ ≤ R := by rwa [← dist_eq_norm]
  exact h.fitted ⟨he,hu⟩ (mem_closedBall.mpr (dist_eq_norm y x).le)

theorem blend_of_pairs [FiniteDimensional ℝ E] (hC : 1 ≤ C) (hε : 0 ≤ ε) (hR : 0 < R)
    (hp : ∀ r ∈ Ioc (0:ℝ) R, ∀ s ∈ Ioc (0:ℝ) R,
      ∃ k ∈ candidates F C ε r x u, ∃ l ∈ candidates F C ε s x u,
        k ≤ l+ε+ε*max (Real.log s-Real.log r) 0) :
    ∃ b, Profile F C ε R x u b := by
  let K (i : Ioc (0:ℝ) R) := candidates F C ε i x u
  have hn (i : Ioc (0:ℝ) R) : (K i).Nonempty := by
    obtain ⟨k,hk,_⟩ := hp i i.property i i.property
    exact ⟨k,hk⟩
  have hh (i : Ioc (0:ℝ) R) :
      (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i) ∧ K i ⊆ Icc (1:ℝ) C :=
    ⟨hn i,candidates_compact _ _ _ _ _ _,candidates_convex _ _ _ _ _ _,fun _ h => h.1.2⟩
  obtain ⟨b,hb,he⟩ := Blend.select hC hε hε (fun i : Ioc (0:ℝ) R => Real.log i) K hh
    (fun i j => hp i i.property j j.property)
  have ht : Motion F C x u := (hn ⟨R,hR,le_rfl⟩).choose_spec.1.1
  refine ⟨b,ht,hb,fun r hr => ?_⟩
  obtain ⟨k,hk,hk'⟩ := he ⟨r,hr⟩
  exact ⟨⟨ht,hb.bounds _⟩,fun y hy => (hk.2 y hy).change_rate hy hk'⟩

end UniqueCFT.Rigidity.Velocity.Ball
end
