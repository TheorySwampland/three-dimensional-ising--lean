module

public import UniqueCFT.Analysis.Rigidity.Curl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A second route to the slope estimate. A short path to the zero set
inside a controlled sublevel suffices. It need not vary continuously
with its initial point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric Finset
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

def Passage (S : Set E) (v : E → ℝ) (D α : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0:E), ∃ p : ℝ → E, p 0 = x ∧ v (p 1) = 0 ∧
    (∀ t ∈ Icc (0:ℝ) 1, p t ∈ S ∧ v (p t) ≤ D * v x) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖p s-p t‖ ≤ D*(v x)^α*|s-t|

variable [NormedSpace ℝ E] {S : Set E} {v H : E → ℝ} {ω : Form E}
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {r C D K α : ℝ}

theorem Primitive.along (h : Primitive S v ω H C)
    (hr : 0 < r) (hs : S ⊆ closedBall (0:E) r) (hK : 0 ≤ K)
    (hw : ∀ x ∈ S, ‖ω x‖ ≤ K*v x) (hD : 0 < D)
    {x : E} (hx : 0 < v x) {p : ℝ → E} (hp₀ : p 0 = x) (hp₁ : v (p 1) = 0)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ S ∧ v (p t) ≤ D * v x)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖p s-p t‖ ≤ D*(v x)^α*|s-t|) :
    |H x| ≤ (K*D+C*(2*r)*(2*D+1))*D*(v x)^(1+α) := by
  let L := D*(v x)^α
  let A := K*D+C*(2*r)*(2*D+1)
  have hc := h.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨δ,hδ,hu⟩ := h.close _ hx
  have he : Tendsto (fun n : ℕ => L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hδn,hn⟩ := ((he.eventually_le_const hδ).and (eventually_gt_atTop 0)).exists
  let u (i : ℕ) := p (time n i)
  have hm (i : ℕ) (hi : i ≤ n) : u i ∈ S ∧ v (u i) ≤ D * v x ∧ ‖u i‖ ≤ r := by
    obtain ⟨hs',hv⟩ := hp _ (time_mem hn hi)
    exact ⟨hs',hv,by simpa only [dist_zero_right] using mem_closedBall.mp (hs hs')⟩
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
    obtain ⟨hi₀,hv₀,hr₀⟩ := hm i hin.le
    obtain ⟨hi₁,hv₁,hr₁⟩ := hm (i+1) hin
    have hclose := hu _ hi₀ _ hi₁ ((hd i hin).trans hδn)
    have hedge := edge_le ω ((hw _ hi₀).trans (mul_le_mul_of_nonneg_left hv₀ hK))
      ((hw _ hi₁).trans (mul_le_mul_of_nonneg_left hv₁ hK))
    have hle : C*(‖u i‖+‖u (i+1)‖)*(v (u i)+v (u (i+1))+v x) ≤
        C*(2*r)*((2*D+1)*v x) := by
      calc
        _ ≤ C*(‖u i‖+‖u (i+1)‖)*((2*D+1)*v x) :=
          mul_le_mul_of_nonneg_left (by linarith only [hv₀,hv₁]) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hr₀,hr₁]) hc) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd i hin) (mul_nonneg hA hx.le))
    have h' := hclose.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    unfold A
    linarith only [hedge,h',abs_sub_abs_le_abs_sub (H (u (i+1))-H (u i))
      (edge ω (u i) (u (i+1)))]
  · rw [card_range,nsmul_eq_mul,mul_left_comm,mul_div_cancel₀ _ (by positivity),
      Real.rpow_add hx,Real.rpow_one]
    unfold A L
    ring

theorem Relative.hasCenter_of_passage [ProperSpace E] (h : Relative G f)
    (hgeom : ∀ r > (0:ℝ), ∃ S ∈ 𝓝 (0:E), S ⊆ closedBall (0:E) r ∧
      Nonempty (ControlledCone S (fun x => ‖f x‖)) ∧
      ∃ D > (0:ℝ), ∃ α ∈ Ioc (0:ℝ) 1, Passage S (fun x => ‖f x‖) D α) :
    Nonempty (Center f) := by
  obtain ⟨K,hK,r,hr,hs⟩ := h.ball
  obtain ⟨S,hn,ht,⟨q⟩,D,hD,α,hα,hp⟩ := hgeom r hr
  obtain ⟨hw,hu⟩ := hs r le_rfl
  have hb : ∀ x ∈ S, ‖paired G f x‖ ≤ K*‖f x‖ := fun x hx => hw x (ht hx)
  have hc : Circulation S (fun x => ‖f x‖) (paired G f) K := by
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hu ε hε
    exact ⟨δ,hδ,fun x hx y hy z hz => hd x (ht hx) y (ht hy) z (ht hz)⟩
  obtain ⟨H,C,hH⟩ := q.primitive hK (fun _ _ => norm_nonneg _) hb hc
  obtain ⟨κ,hκ,ha⟩ := h.positive
  have hf := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  have hC := hH.nonneg
  refine ⟨hH.center hn hf (paired_flat h.field hf h.vanishes) (half_pos hκ)
    (Eventually.mono hn hb) ((paired_pos h.field.continuousAt hκ ha).mono fun x hu => hu (f x))
    hα.1 hα.2 (B := (K*D+C*(2*r)*(2*D+1))*D+1) (by positivity) ?_⟩
  filter_upwards [hp,hn] with x hx hs'
  obtain ⟨p,h₀,h₁,hm,hv⟩ := hx
  rcases (norm_nonneg (f x)).eq_or_lt with hx | hx
  · rw [hH.vanishes x hs' hx.symm,abs_zero]
    positivity
  exact (hH.along hr ht hK hb hD hx h₀ h₁ hm hv).trans
    (mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity))

end UniqueCFT.Rigidity
end
