module

public import UniqueCFT.Analysis.Rigidity.Velocity.Semiconvex
public import UniqueCFT.Analysis.Rigidity.Chain.Relax
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform semiconvex test near a flat analytic residual. Adding
a small multiple of it to the outgoing radial vector provides a
velocity whenever it pays the negative radial derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric Filter
open scoped Topology RealInnerProductSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ E]
    {f : E → Y} {x y : E} {r K t : ℝ} {S : Set E}

theorem semiconvex_radius [CompleteSpace Y] (hf : AnalyticAt ℝ f 0)
    (h₀ : fderiv ℝ f 0 = 0) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), SemiconvexTest (closedBall 0 r) f K := by
  obtain ⟨L,T,hT,hL⟩ := (hf.fderiv.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((show ∀ᶠ x in 𝓝 (0:E), x ∈ T from hT).and hf.eventually_analyticAt)
  have hd (x : E) (hx : x ∈ closedBall (0:E) r) := (h hx).2.differentiableAt
  refine ⟨L,L.coe_nonneg,r,hr,semiconvex_of_taylor L.coe_nonneg hd ?_ ?_⟩
  · intro x hx
    have hh := lipschitzOnWith_iff_norm_sub_le.mp hL (h hx).1 (mem_of_mem_nhds hT)
    simpa only [h₀,sub_zero] using hh
  intro x hx y hy
  rw [sq,← mul_assoc]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f)
    (f' := fderiv ℝ f) (φ := fderiv ℝ f x)
    (s := closedBall (0:E) r ∩ closedBall x ‖y-x‖)
    (fun z hz => (hd z hz.1).hasFDerivAt.hasFDerivWithinAt) ?_
    ((convex_closedBall _ _).inter (convex_closedBall _ _))
    ⟨hx,mem_closedBall_self (norm_nonneg _)⟩ ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
  intro z hz
  exact (lipschitzOnWith_iff_norm_sub_le.mp hL (h hz.1).1 (h hx).1).trans
    (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz.2) L.coe_nonneg)

theorem SemiconvexTest.outward (h : SemiconvexTest S f K) (ht : 0 ≤ t)
    (hu : t*K ≤ 1/2) (hx : x ∈ S) :
    ‖x+t • radialTest f x‖ ≤ 2*‖x‖ ∧ ‖x‖^2/2 ≤ ⟪x,x+t • radialTest f x⟫ := by
  have he : ‖t • radialTest f x‖ ≤ ‖x‖/2 := by
    rw [norm_smul_of_nonneg ht]
    have hp := mul_le_mul_of_nonneg_right hu (norm_nonneg x)
    linarith only [hp,mul_le_mul_of_nonneg_left (h.size x hx) ht]
  have hb := (real_inner_le_norm x (-(t • radialTest f x))).trans
    (mul_le_mul_of_nonneg_left (show ‖-(t • radialTest f x)‖ ≤ ‖x‖/2 by rw [norm_neg]; exact he)
      (norm_nonneg x))
  rw [inner_neg_right] at hb
  rw [inner_add_right,real_inner_self_eq_norm_sq]
  exact ⟨by linarith only [he,norm_add_le x (t • radialTest f x),norm_nonneg x],
    by linarith only [hb]⟩

theorem SemiconvexTest.speed (h : SemiconvexTest S f K) (ht : 0 ≤ t)
    (hu : t*K ≤ 1/2)
    (hr : ∀ x ∈ S, 0 ≤ ⟪radialTest f x,x⟫ + t*‖radialTest f x‖^2) :
    Chain.MildSpeed S (squared f) 2 := by
  intro n p hp
  refine ⟨fun i => -(p i+t • radialTest f (p i)),?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb⟩ := h.outward ht hu (hp i hi)
    rw [norm_neg,inner_neg_right,map_neg,radialTest_derivative (h.smooth _ (hp i hi))]
    refine ⟨ha,by linarith only [hb],?_⟩
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (mul_nonneg (by positivity) (hr _ (hp i hi)))
  intro i hi
  have hh := mul_le_mul_of_nonneg_left (h.lower _ (hp i hi.le) _ (hp (i+1) hi)) ht
  have hk := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖p (i+1)-p i‖)
  have he : -(p (i+1)+t • radialTest f (p (i+1))) - -(p i+t • radialTest f (p i)) =
      -(p (i+1)-p i+t • (radialTest f (p (i+1))-radialTest f (p i))) := by
    rw [smul_sub]
    abel
  rw [he,inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [hh,hk,sq_nonneg ‖p (i+1)-p i‖]

end UniqueCFT.Rigidity.Velocity
end
