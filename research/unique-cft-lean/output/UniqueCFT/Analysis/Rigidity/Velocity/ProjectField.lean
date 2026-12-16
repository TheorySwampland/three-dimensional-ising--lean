module

public import UniqueCFT.Analysis.Rigidity.Velocity.GrovePrefix
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectDerivative
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectEdge
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectRadius
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectPrice
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stop the projected velocities at the value of the analytic
observable. A single field works on every positive point of the ball.
Extra linear observations are retained up to a displacement of order
the observable itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {N B : ℕ} {C q δ R r ε : ℝ}

private theorem size {x u : E} {k b : ℝ} (hr : 0 < r) (hk : 1 ≤ k) (hb : b < k)
    (hs : (k+b)*r ≤ 1) (hx : x ∈ closedBall (0:E) r) (h : ‖u-k • x‖ ≤ b*r) :
    ‖u‖ ≤ 1 ∧ (‖x‖ = r → 0 < ⟪x,u⟫) := by
  have h₀ := zero_le_one.trans hk
  constructor
  · refine (norm_le_norm_sub_add u (k • x)).trans ?_
    rw [norm_smul_of_nonneg h₀]
    linarith only [h,hs,mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) h₀]
  intro he
  have hi := (abs_le.mp ((abs_real_inner_le_norm x (u-k • x)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg x)))).1
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he] at hi
  linarith only [hi,mul_lt_mul_of_pos_right hb (sq_pos_of_pos hr)]

variable [FiniteDimensional ℝ E]

theorem field (H : E → Set (E × ℝ)) (hq : q ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ δ)
    (hB : Module.finrank ℝ E+1 ≤ B)
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hC : 1 ≤ C) (he : 0 < ε) (hR : 0 < R)
    (ht : ∀ r ∈ Ioc (0:ℝ) R, ∀ n : ℕ, ∀ x ∈ closedBall (0:E) r,
      (-Real.log r) • x ∈ Grove.K (closedBall 0 r) H B q δ n r x)
    (hl : ∀ x ∈ closedBall (0:E) R, ∀ v : E, (∀ h ∈ H x, 0 ≤ ⟪h.1,v⟫+h.2) →
      (-Real.log (F x)-C)*F x ≤ fderiv ℝ F x v) :
    ∃ D > (0:ℝ), ∃ R' > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R', ∃ U : E → E,
      ∀ x ∈ closedBall (0:E) r, 0 < F x →
        ‖U x‖ ≤ 1 ∧ (‖x‖ = r → 0 < ⟪x,U x⟫) ∧
        (∃ V : E, (∀ h ∈ H x, 0 ≤ ⟪h.1,V⟫+h.2) ∧ ‖U x-V‖ ≤ D*F x) ∧
        (-Real.log (F x))/2 * F x ≤ fderiv ℝ F x (U x) ∧
        ∀ y ∈ closedBall (0:E) r, 0 < F y →
          -(ε*min (-Real.log (F x)) (-Real.log (F y)))*‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫ := by
  obtain ⟨N,hN⟩ := local_net E
  obtain ⟨b,hb,hp⟩ := price N hd hq (half_pos he)
  obtain ⟨a,ha,hs⟩ := radius hF hz hn hC hq hd he zero_lt_one
  let D := 2*δ/(1-q)/q
  have hD : 0 ≤ D := div_nonneg (div_nonneg (mul_nonneg zero_le_two hd)
    (sub_nonneg.mpr hq.2.le)) hq.1.le
  refine ⟨D+1,by positivity,min R (min b a),lt_min hR (lt_min hb ha),?_⟩
  intro r hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr.2
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  obtain ⟨hlog,hlow,hprice,hsize,hpos,hbound,hlip⟩ := hs r ⟨hr.1,h₄⟩
  let S := closedBall (0:E) r
  have hnet : Nets S N := fun t ht => hN t ht S (isCompact_closedBall _ _)
  obtain ⟨U,hU,V,hV,htail⟩ := tower_limit hq.1 hq.2 hr.1 hd (fun n =>
    Grove.prefix hnet (convex_closedBall _ _) hq hr.1 hlog hB hd (ht r ⟨hr.1,h₁⟩ n))
  refine ⟨fun x => curve q r U (F x) x,?_⟩
  intro x hx hfx
  have hx' : F x ∈ Ioc (0:ℝ) r := ⟨hfx,(hbound x hx).1⟩
  have hmove (i : ℕ) : ‖U i x-U 0 x‖ ≤ (2*δ/(1-q))*r := by
    simpa only [pow_zero,one_mul] using
      (hU i).tail hq.1 hq.2 hr.1 hd (Nat.zero_le i) hx
  have hm := curve_move hq hr.1 hx' U x hmove
  rw [(hU 0).start _ hx] at hm
  obtain ⟨hsmall,hout⟩ := size hr.1 hlog hpos hsize hx hm
  refine ⟨hsmall,hout,⟨V x,hV _ hx,?_⟩,?_,?_⟩
  · rw [norm_sub_rev]
    exact (curve_tail hq hr.1 hd V U x hx' (htail x hx)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hfx.le)
  · exact curve_derivative hq hr.1 hd hC V U x hx' (hbound x hx).2 (htail x hx)
      (hl x (closedBall_subset_closedBall h₁ hx) _ (hV x hx))
      (hlow.trans (neg_le_neg (Real.log_le_log hfx hx'.2)))
  intro y hy hfy
  rw [← neg_mul]
  exact curve_edge hq hr.1 hd he hU (hp r ⟨hr.1,h₃⟩) hx hy hx'
    ⟨hfy,(hbound y hy).1⟩ (hlip _ hx _ hy) hprice

end UniqueCFT.Rigidity.Velocity.Pass
end
