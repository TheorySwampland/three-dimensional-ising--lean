module

public import UniqueCFT.Analysis.Rigidity.Primitive
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subdivide a straight chord before taking the tolerance in the
polygonal comparison to zero. The resulting estimate is valid for the
whole chord, without any dependence on a mesh or a local modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Finset
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v H : E → ℝ} {ω : Form E} {C : ℝ}

theorem Primitive.chord (h : Primitive S v ω H C) {x y : E} {L : E →L[ℝ] ℝ}
    {R V M : ℝ} (hV : 0 ≤ V)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, let z := x + t • (y-x)
      z ∈ S ∧ ‖z‖ ≤ R ∧ v z ≤ V ∧ ‖ω z-L‖ ≤ M) :
    |H y-H x-L (y-x)| ≤ (M+C*(2*R)*(2*V))*‖y-x‖ := by
  have hlim : Tendsto (fun ε : ℝ => (M+C*(2*R)*(2*V+ε))*‖y-x‖) (𝓝[>] 0)
      (𝓝 ((M+C*(2*R)*(2*V))*‖y-x‖)) := by
    have hu : Continuous (fun ε : ℝ => (M+C*(2*R)*(2*V+ε))*‖y-x‖) := by fun_prop
    simpa only [add_zero] using (hu.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ,hδ,hd⟩ := h.close ε hε
  have he : Tendsto (fun n : ℕ => ‖y-x‖/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hδn,hn⟩ := ((he.eventually_le_const hδ).and (eventually_gt_atTop 0)).exists
  let u (i : ℕ) := x + time n i • (y-x)
  have h₀ : u 0 = x := by simp [u,time_start]
  have h₁ : u n = y := by simp [u,time_finish hn]
  have hu (i : ℕ) (hi : i ≤ n) :
      u i ∈ S ∧ ‖u i‖ ≤ R ∧ v (u i) ≤ V ∧ ‖ω (u i)-L‖ ≤ M := hb _ (time_mem hn hi)
  have hstep (i : ℕ) : ‖u (i+1)-u i‖ = ‖y-x‖/(n:ℝ) := by
    rw [show u (i+1)-u i = (time n (i+1)-time n i) • (y-x) by
      simp only [u,add_sub_add_left_eq_sub,sub_smul],time_step,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),one_div,inv_mul_eq_div]
  let p (i : ℕ) := H (u i)-L (u i)
  have ht : H y-H x-L (y-x) = ∑ i ∈ range n, (p (i+1)-p i) := by
    rw [sum_range_sub]
    simp only [p,h₀,h₁,map_sub]
    ring
  rw [ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    ((M+C*(2*R)*(2*V+ε))*(‖y-x‖/n)) ?_).trans_eq ?_)
  · intro i hi
    have hin := mem_range.mp hi
    obtain ⟨hs,hr,hv,hm⟩ := hu i hin.le
    obtain ⟨hs',hr',hv',hm'⟩ := hu (i+1) hin
    have h₁ := hd _ hs _ hs' ((hstep i).le.trans hδn)
    have h₂ := edge_le (fun z => ω z-L) (x := u i) (y := u (i+1)) hm hm'
    have h₃ : |p (i+1)-p i| ≤
        |edge (fun z => ω z-L) (u i) (u (i+1))| +
        |H (u (i+1))-H (u i)-edge ω (u i) (u (i+1))| := by
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1
      simp only [p,edge,sub_apply,map_sub]
      ring
    rw [← hstep i,add_mul]
    refine h₃.trans (add_le_add h₂ (h₁.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))))
    have hε' : 0 < ε := hε
    have hc := h.nonneg
    calc
      _ ≤ C*(‖u i‖+‖u (i+1)‖)*(2*V+ε) :=
        mul_le_mul_of_nonneg_left (by linarith only [hv,hv']) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hr,hr']) hc) (by positivity)
  · rw [card_range,nsmul_eq_mul,mul_left_comm,mul_div_cancel₀ _ (by positivity)]

end UniqueCFT.Rigidity
end
