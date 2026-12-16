module

public import UniqueCFT.Analysis.Rigidity.Chain.Radius
public import UniqueCFT.Analysis.Rigidity.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the uniform chord inequality of a weak primitive
along a short passage to the zero set. The estimate does not
depend on a containing ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Finset
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {v H : E → ℝ} {ω : Form E} {C D K α : ℝ}

theorem WeakPrimitive.along (h : WeakPrimitive S v ω H C)
    (hK : 0 ≤ K)
    (hw : ∀ x ∈ S, ‖ω x‖ ≤ K*v x) (hD : 0 < D)
    {x : E} (hx : 0 < v x) {p : ℝ → E} (hp₀ : p 0 = x) (hp₁ : v (p 1) = 0)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ S ∧ v (p t) ≤ D * v x)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖p s-p t‖ ≤ D*(v x)^α*|s-t|) :
    |H x| ≤ (K*D+C*(2*D+1))*D*(v x)^(1+α) := by
  let L := D*(v x)^α
  let A := K*D+C*(2*D+1)
  have hc := h.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨δ,hδ,hu⟩ := h.close _ hx
  have he : Tendsto (fun n : ℕ => L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hδn,hn⟩ := ((he.eventually_le_const hδ).and (eventually_gt_atTop 0)).exists
  let u (i : ℕ) := p (time n i)
  have hm (i : ℕ) (hi : i ≤ n) : u i ∈ S ∧ v (u i) ≤ D * v x :=
    hp _ (time_mem hn hi)
  have hd (i : ℕ) (hi : i < n) : ‖u (i+1) - u i‖ ≤ L/n := by
    refine (hl _ (time_mem hn hi) _ (time_mem hn hi.le)).trans_eq ?_
    rw [time_step,abs_of_nonneg (by positivity),mul_one_div]
  have ht : -H x = ∑ i ∈ range n, (H (u (i+1))-H (u i)) := by
    rw [sum_range_sub (fun i => H (u i))]
    simp only [u,time_start,time_finish hn,hp₀,h.vanishes _ (hp 1 (right_mem_Icc.mpr zero_le_one)).1 hp₁,
      zero_sub]
  rw [← abs_neg,ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    (A*v x*(L/n)) ?_).trans_eq ?_)
  · intro i hi
    have hin := mem_range.mp hi
    obtain ⟨hi₀,hv₀⟩ := hm i hin.le
    obtain ⟨hi₁,hv₁⟩ := hm (i+1) hin
    have hclose := hu _ hi₀ _ hi₁ ((hd i hin).trans hδn)
    have hedge := edge_le ω ((hw _ hi₀).trans (mul_le_mul_of_nonneg_left hv₀ hK))
      ((hw _ hi₁).trans (mul_le_mul_of_nonneg_left hv₁ hK))
    have hle : C*(v (u i)+v (u (i+1))+v x) ≤ C*((2*D+1)*v x) :=
      mul_le_mul_of_nonneg_left (by linarith only [hv₀,hv₁]) hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd i hin) (mul_nonneg hA hx.le))
    have h' := hclose.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    unfold A
    linarith only [hedge,h',abs_sub_abs_le_abs_sub (H (u (i+1))-H (u i))
      (edge ω (u i) (u (i+1)))]
  · rw [card_range,nsmul_eq_mul,mul_left_comm,mul_div_cancel₀ _ (by positivity),
      Real.rpow_add hx,Real.rpow_one]
    unfold A L
    ring

end UniqueCFT.Rigidity
end
