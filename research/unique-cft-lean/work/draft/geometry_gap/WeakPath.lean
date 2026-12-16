module

public import UniqueCFT.Analysis.Rigidity.Chain.Radius
public import UniqueCFT.Analysis.Rigidity.Passage
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the radius-independent error on a path with a uniform
speed bound. The same estimate gives the local gain on a segment and
the power bound on a short path ending at a zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.WeakPrimitive

open Set Filter Metric Finset
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v H : E → ℝ} {ω : Form E}
    {C V L M K α D : ℝ} {p : ℝ → E} {x y : E}

theorem path (h : WeakPrimitive S v ω H C) {A : E →L[ℝ] ℝ}
    (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ S ∧ v (p t) ≤ V ∧ ‖ω (p t)-A‖ ≤ M)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖p s-p t‖ ≤ L*|s-t|) :
    |H (p 1)-H (p 0)-A (p 1-p 0)| ≤ (M+C*(2*V))*L := by
  have hc := h.nonneg
  have hu : Continuous (fun ε : ℝ => (M+C*(2*V+ε))*L) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => (M+C*(2*V+ε))*L) (𝓝[>] 0) (𝓝 ((M+C*(2*V))*L)) := by
    simpa only [add_zero] using (hu.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  obtain ⟨δ,hδ,hd⟩ := h.close ε he
  have hlim : Tendsto (fun n : ℕ => L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hδn,hn⟩ := ((hlim.eventually_le_const hδ).and (eventually_gt_atTop 0)).exists
  let u (i : ℕ) := p (time n i)
  let q (i : ℕ) := H (u i)-A (u i)
  have hsum : H (p 1)-H (p 0)-A (p 1-p 0) = ∑ i ∈ range n, (q (i+1)-q i) := by
    rw [sum_range_sub]
    simp only [q,u,time_start,time_finish hn,map_sub]
    ring
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    ((M+C*(2*V+ε))*(L/n)) ?_).trans_eq ?_)
  · intro i hi
    have hin := mem_range.mp hi
    have hstep : ‖u (i+1)-u i‖ ≤ L/n := by
      refine (hl _ (time_mem hn hin) _ (time_mem hn hin.le)).trans_eq ?_
      rw [time_step,abs_of_nonneg (by positivity),mul_one_div]
    obtain ⟨hs,hv,hm⟩ := hb _ (time_mem hn hin.le)
    obtain ⟨hs',hv',hm'⟩ := hb _ (time_mem hn hin)
    have h₁ := hd _ hs _ hs' (hstep.trans hδn)
    have h₂ := edge_le (fun z => ω z-A) (x := u i) (y := u (i+1)) hm hm'
    have h₃ : |q (i+1)-q i| ≤
        |edge (fun z => ω z-A) (u i) (u (i+1))| +
        |H (u (i+1))-H (u i)-edge ω (u i) (u (i+1))| := by
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1
      simp only [q,edge,sub_apply,map_sub]
      ring
    refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hstep
      (show 0 ≤ M+C*(2*V+ε) by positivity)))
    rw [add_mul]
    exact add_le_add h₂ (h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hv,hv']) hc) (norm_nonneg _)))
  · rw [card_range,nsmul_eq_mul,mul_left_comm,mul_div_cancel₀ _ (by positivity)]

theorem along (h : WeakPrimitive S v ω H C) (hK : 0 ≤ K)
    (hw : ∀ x ∈ S, ‖ω x‖ ≤ K*v x) (hD : 0 < D)
    (hx : 0 < v x) (hp₀ : p 0 = x) (hp₁ : v (p 1) = 0)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ S ∧ v (p t) ≤ D * v x)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖p s-p t‖ ≤ D*(v x)^α*|s-t|) :
    |H x| ≤ (K+2*C)*D^2*(v x)^(1+α) := by
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      p t ∈ S ∧ v (p t) ≤ D*v x ∧ ‖ω (p t)-0‖ ≤ K*(D*v x) := by
    rw [sub_zero]
    exact ⟨(hp t ht).1,(hp t ht).2,(hw _ (hp t ht).1).trans
      (mul_le_mul_of_nonneg_left (hp t ht).2 hK)⟩
  have hu := h.path (by positivity) (by positivity) hb hl
  rw [hp₀,h.vanishes _ (hp 1 (right_mem_Icc.mpr zero_le_one)).1 hp₁,
    zero_apply,sub_zero,zero_sub,abs_neg] at hu
  exact hu.trans_eq (by rw [Real.rpow_add hx,Real.rpow_one]; ring)

end UniqueCFT.Rigidity.WeakPrimitive
end
