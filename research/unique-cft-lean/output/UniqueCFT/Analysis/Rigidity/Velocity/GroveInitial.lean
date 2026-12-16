module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveJoin
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveMotion
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same affine root velocity satisfies the tests of every
depth. The constants are fixed before the tree is chosen, as the
line selection sees only the space and the angular error bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {H : E → Set (E × ℝ)} {B n : ℕ} {C D δ r q a R : ℝ} {x g : E}

theorem chart (hB : 0 < B) (hr : 0 < r) (hq : 0 < q) (hq' : q ≤ 1/4)
    (hb : 4*(B:ℝ)*q ≤ 1) (hD : 0 ≤ D) (hδ : 2*(B:ℝ)*D ≤ δ*q)
    (hx : x ∈ S) (h : test S H B q δ n r x g a) :
    Nonempty (Chart S H B D δ r x g a) := by
  induction n generalizing x r g a with
  | zero => exact chart_leaf hr hx h
  | succ n ih =>
    obtain ⟨y,w,b,hy,rfl,rfl⟩ := h
    exact join hB hr hq hq' hb hD hδ (fun i => (hy i).2.1) fun i =>
      Classical.choice (ih (mul_pos hq hr) (hy i).1 (hy i).2.2)

theorem Motion.initial (h : Motion (closedBall (0:E) R) H C D)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hB : 0 < B) (hq : 0 < q) (hq' : q ≤ 1/4)
    (hb : 4*(B:ℝ)*q ≤ 1) (hδ : 2*(B:ℝ)*D ≤ δ*q) (hc : C+21 ≤ δ)
    (n : ℕ) (hr : r ∈ Ioc (0:ℝ) R) :
    ∀ x ∈ closedBall (0:E) r, (-Real.log r) • x ∈ K (closedBall 0 r) H B q δ n r x := by
  intro x hx g a ht
  obtain ⟨U⟩ := chart hB hr.1 hq hq' hb hD hδ hx ht
  let _ := U.finite
  obtain ⟨V,hV,hp,hh⟩ := h U.p U.A U.z
    (fun i => closedBall_subset_closedBall hr.2 (U.site i)) U.travel U.error
  exact U.read V hV hh _ ((root_dist hr.1 hC (mem_closedBall_zero_iff.mp hx)
    (mem_closedBall_zero_iff.mp (U.site U.first)) (U.affine _) (hp _)).trans
    (mul_le_mul_of_nonneg_right hc hr.1.le))

theorem Motion.allocate (h : Motion (closedBall (0:E) R) H C D)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hB : 0 < B) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ δ ≥ (0:ℝ), ∀ n : ℕ, ∀ r ∈ Ioc (0:ℝ) R,
      ∀ x ∈ closedBall (0:E) r, (-Real.log r) • x ∈ K (closedBall 0 r) H B q δ n r x := by
  let q := 1/(4*((B:ℝ)+1))
  have hq : 0 < q := by unfold q; positivity
  have hb : 4*((B:ℝ)+1)*q = 1 :=
    mul_one_div_cancel (by positivity : 4*((B:ℝ)+1) ≠ 0)
  have ha : 4*(B:ℝ)*q ≤ 1 := by linarith only [hb,hq]
  have hx : q ≤ 1/4 := by
    linarith only [hb,mul_nonneg (Nat.cast_nonneg B) hq.le]
  let δ := max (C+21) (2*(B:ℝ)*D/q)
  have hc : C+21 ≤ δ := le_max_left _ _
  have hd : 2*(B:ℝ)*D ≤ δ*q := (div_le_iff₀ hq).mp (le_max_right _ _)
  exact ⟨q,⟨hq,by linarith only [hx]⟩,δ,by linarith only [hc,hC],
    fun n _ hr => h.initial hC (zero_le_one.trans hD) hB hq hx ha hd hc n hr⟩

end UniqueCFT.Rigidity.Velocity.Grove
end
