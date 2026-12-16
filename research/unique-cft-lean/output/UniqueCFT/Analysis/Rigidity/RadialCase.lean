module

public import UniqueCFT.Analysis.Rigidity.Curl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A direct construction when the order of vanishing is uniform
transverse to a linear fixed locus. The order can be arbitrary and
the locus can have positive dimension. No gradient inequality or
definable selection is needed in this case. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure TransverseOrder (f : E → E) where
  P : E →L[ℝ] E
  proj : ∀ x, P (P x) = P x
  n : ℕ
  positive : 0 < n
  D : ℝ
  one : 1 ≤ D
  compare : ∀ᶠ x in 𝓝 (0:E), ‖P x‖^n ≤ D*‖f x‖ ∧ ‖f x‖ ≤ D*‖P x‖^n

variable {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {H : E → ℝ} {ω : Form E}
    {r K C : ℝ}

namespace TransverseOrder

variable (d : TransverseOrder f)

theorem pos : 0 < d.D := zero_lt_one.trans_le d.one

theorem control {x y : E} (hx : ‖d.P x‖^d.n ≤ d.D*‖f x‖)
    (hy : ‖f y‖ ≤ d.D*‖d.P y‖^d.n) (he : ‖d.P y‖ ≤ ‖d.P x‖) :
    ‖f y‖ ≤ d.D^2 * ‖f x‖ := by
  have ht := (pow_le_pow_left₀ (norm_nonneg _) he d.n).trans hx
  exact hy.trans ((mul_le_mul_of_nonneg_left ht d.pos.le).trans_eq (by ring))

theorem norm_step {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : E) : ‖t • x‖ ≤ ‖x‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

def radial (hb : ∀ x ∈ closedBall (0:E) r,
    ‖d.P x‖^d.n ≤ d.D*‖f x‖ ∧ ‖f x‖ ≤ d.D*‖d.P x‖^d.n) :
    ControlledCone (closedBall (0:E) r) (fun x => ‖f x‖) where
  path t x := t • x
  C := d.D^2
  one := one_le_pow₀ d.one
  start := fun x _ => zero_smul _ _
  finish := fun x _ => one_smul _ _
  stays := by
    intro t ht x hx
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    exact (norm_step ht _).trans hx
  height := by
    intro t ht x hx
    have hy : t • x ∈ closedBall (0:E) r := by
      rw [mem_closedBall,dist_zero_right] at hx ⊢
      exact (norm_step ht _).trans hx
    exact d.control (hb _ hx).1 (hb _ hy).2 (by rw [map_smul]; exact norm_step ht _)
  speed := by
    intro x _ s _ t _
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm |s-t|]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ d.one)) (abs_nonneg _)
  space := by
    intro t ht x _ y _
    rw [← smul_sub]
    exact (norm_step ht _).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d.one))

theorem power (x : E) (hx : ‖d.P x‖^d.n ≤ d.D*‖f x‖) :
    ‖d.P x‖ ≤ d.D^((d.n:ℝ)⁻¹)*‖f x‖^((d.n:ℝ)⁻¹) := by
  rw [← Real.mul_rpow d.pos.le (norm_nonneg _)]
  have hn := d.positive
  exact (Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne').symm.le.trans
    (Real.rpow_le_rpow (by positivity) hx (by positivity))

theorem charge (h : Primitive (closedBall (0:E) r) (fun x => ‖f x‖) ω H C)
    (hr : 0 < r) (hK : 0 ≤ K) (hw : ∀ x ∈ closedBall (0:E) r, ‖ω x‖ ≤ K*‖f x‖)
    (hb : ∀ x ∈ closedBall (0:E) r,
      ‖d.P x‖^d.n ≤ d.D*‖f x‖ ∧ ‖f x‖ ≤ d.D*‖d.P x‖^d.n) :
    ∃ B > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), |H x| ≤ B*‖f x‖^(1+(d.n:ℝ)⁻¹) := by
  have hc := h.nonneg
  have hD := d.pos
  have hn := d.positive
  let A := (K+4*C*r)*d.D^2
  refine ⟨(A+1)*d.D^((d.n:ℝ)⁻¹),by unfold A; positivity,?_⟩
  have ht : Tendsto (fun x : E => x-d.P x) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,map_zero,sub_zero] using
      ((tendsto_id (x := 𝓝 (0:E))).sub (d.P.continuous.tendsto 0))
  have he : ∀ᶠ x in 𝓝 (0:E), x ∈ closedBall (0:E) r := closedBall_mem_nhds _ hr
  filter_upwards [he,ht.eventually he] with x hx hy
  let y := x-d.P x
  have hxy : x-y = d.P x := sub_sub_cancel x _
  have hpy : d.P y = 0 := by rw [show y = x-d.P x from rfl,map_sub,d.proj,sub_self]
  have hfy : ‖f y‖ = 0 := by
    have hb' := (hb y hy).2
    rw [hpy,norm_zero,zero_pow hn.ne',mul_zero] at hb'
    exact hb'.antisymm (norm_nonneg _)
  let V := d.D^2*‖f x‖
  have hu : |H x-H y-(0 : E →L[ℝ] ℝ) (x-y)| ≤
      (K*V+C*(2*r)*(2*V))*‖x-y‖ := by
    refine h.chord (by unfold V; positivity) ?_
    intro t ht
    let z := y+t • (x-y)
    have hz : z ∈ closedBall (0:E) r := (convex_closedBall _ _).add_smul_sub_mem hy hx ht
    have hle : ‖d.P z‖ ≤ ‖d.P x‖ := by
      rw [show z = y+t • (x-y) from rfl,map_add,hpy,map_smul,hxy,d.proj,zero_add]
      exact norm_step ht _
    have hv : ‖f z‖ ≤ V := d.control (hb x hx).1 (hb z hz).2 hle
    refine ⟨hz,by simpa only [dist_zero_right] using mem_closedBall.mp hz,hv,?_⟩
    rw [sub_zero]
    exact (hw z hz).trans (mul_le_mul_of_nonneg_left hv hK)
  rw [h.vanishes _ hy hfy,zero_apply,sub_zero,sub_zero,hxy] at hu
  rw [Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one (by positivity),Real.rpow_one]
  refine hu.trans ?_
  calc
    _ = A*‖f x‖*‖d.P x‖ := by unfold A V; ring
    _ ≤ (A+1)*‖f x‖*(d.D^((d.n:ℝ)⁻¹)*‖f x‖^((d.n:ℝ)⁻¹)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _))
        (d.power x (hb x hx).1) (norm_nonneg _) (by unfold A; positivity)
    _ = _ := by ring

end TransverseOrder

theorem Relative.hasCenter_of_order [ProperSpace E] (h : Relative G f)
    (d : TransverseOrder f) : Nonempty (Center f) := by
  obtain ⟨K,hK,r,hr,hs⟩ := h.ball
  obtain ⟨s,hs',hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp d.compare
  let t := min r s
  have ht : 0 < t := lt_min hr hs'
  have hq := d.radial (r := t) (fun _ hx => hb (closedBall_subset_closedBall (min_le_right _ _) hx))
  obtain ⟨hw,hu⟩ := hs t (min_le_left _ _)
  obtain ⟨H,C,hH⟩ := hq.primitive hK (fun _ _ => norm_nonneg _) hw hu
  obtain ⟨B,hB,hc⟩ := d.charge hH ht hK hw
    (fun _ hx => hb (closedBall_subset_closedBall (min_le_right _ _) hx))
  obtain ⟨κ,hκ,hp⟩ := h.positive
  have hf := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  have hn : closedBall (0:E) t ∈ 𝓝 (0:E) := closedBall_mem_nhds _ ht
  have h₁ : (1:ℝ) ≤ d.n := by exact_mod_cast Nat.one_le_of_lt d.positive
  exact ⟨hH.center hn hf (paired_flat h.field hf h.vanishes) (half_pos hκ)
    (Eventually.mono hn hw) ((paired_pos h.field.continuousAt hκ hp).mono fun x hu => hu (f x))
    (inv_pos.mpr (zero_lt_one.trans_le h₁)) (inv_le_one_of_one_le₀ h₁) hB hc⟩

end UniqueCFT.Rigidity
end
