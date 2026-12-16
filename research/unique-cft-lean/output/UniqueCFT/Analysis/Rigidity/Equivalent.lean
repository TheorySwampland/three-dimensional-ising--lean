module

public import UniqueCFT.Analysis.Rigidity.Curl
public import UniqueCFT.Analysis.Rigidity.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The center subspace inherits a Banach norm. A different equivalent
residual, for example the square root of an analytic positive pairing,
can be used for the two finite-dimensional geometric estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
    {v w : E → ℝ} {S : Set E} {A B : ℝ}

def ControlledCone.replace (q : ControlledCone S v) (hA : 0 < A)
    (hv : ∀ x, 0 ≤ w x) (ha : ∀ x, w x ≤ A*v x) (hb : ∀ x, v x ≤ B*w x) :
    ControlledCone S w where
  path := q.path
  C := max q.C (A*q.C*B)
  one := q.one.trans (le_max_left _ _)
  start := q.start
  finish := q.finish
  stays := q.stays
  height := by
    intro t ht x hx
    refine (ha _).trans ((mul_le_mul_of_nonneg_left (q.height t ht x hx) hA.le).trans ?_)
    calc
      A*(q.C*v x) ≤ A*(q.C*(B*w x)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb x) q.pos.le) hA.le
      _ = (A*q.C*B)*w x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hv x)
  speed := fun x hx s hs t ht => (q.speed x hx s hs t ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _)) (abs_nonneg _))
  space := fun t ht x hx y hy => (q.space t ht x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

variable [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem Relative.hasCenter_of_equiv (h : Relative G f)
    (hA : 0 < A) (hB : 0 < B) (hv : ∀ x, 0 ≤ v x)
    (ha : ∀ x, ‖f x‖ ≤ A*v x) (hb : ∀ x, v x ≤ B*‖f x‖)
    (hc : ∀ᶠ x in 𝓝 (0:E), ContinuousAt v x)
    (q : ∀ r > (0:ℝ), ∃ s ∈ Ioc (0:ℝ) r, Nonempty (ControlledCone (closedBall (0:E) s) v))
    (d : Descent v) : Nonempty (Center f) := by
  obtain ⟨K,hK,r,hr,hs⟩ := h.ball
  obtain ⟨s,hs',⟨c⟩⟩ := q r hr
  obtain ⟨κ,hκ,hp⟩ := h.positive
  obtain ⟨hw,ht⟩ := hs s hs'.2
  have hf := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  have hg := paired_flat h.field hf h.vanishes
  have hn : closedBall (0:E) s ∈ 𝓝 (0:E) := closedBall_mem_nhds _ hs'.1
  have he : ∀ᶠ x in 𝓝 (0:E), ‖paired G f x‖ ≤ K*‖f x‖ := Eventually.mono hn hw
  let u := c.replace hA (fun x => norm_nonneg (f x)) ha hb
  obtain ⟨H,C,hH⟩ := u.primitive hK (fun _ _ => norm_nonneg _) hw ht
  have hz : v 0 = 0 := le_antisymm (by simpa only [h.vanishes,norm_zero,mul_zero] using hb 0)
    (hv _)
  have hu : ∀ᶠ x in 𝓝 (0:E), v x = 0 → H x = 0 := by
    filter_upwards [hn] with x hx hzero
    exact hH.vanishes x hx (((ha x).trans_eq (by rw [hzero,mul_zero])).antisymm (norm_nonneg _))
  let D := (K+1)*A
  have hD : 0 ≤ D := by unfold D; positivity
  have hL : ∀ᶠ x in 𝓝 (0:E), ContinuousAt H x ∧
      ∀ᶠ y in 𝓝 x, |H y-H x| ≤ ((D+1)*v x+2*‖y-x‖)*‖y-x‖ := by
    filter_upwards [hH.regular hn hf hg he] with x hx
    refine ⟨hx.1,?_⟩
    filter_upwards [hx.2] with y hy
    refine hy.trans (mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (norm_nonneg _))
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (ha x) (by positivity : 0 ≤ K+1),hv x]
  have hm := d.charge hv hz hc hu hD hL
  have hq := (paired_pos h.field.continuousAt hκ hp).mono
    (fun x hu => hu (f x))
  refine ⟨hH.center hn hf hg (half_pos hκ) he hq d.pos d.le_one
    (B := (D+3)*d.B*B^(1+d.α)) ?_ ?_⟩
  · have := d.cost
    positivity
  filter_upwards [hm] with x hx
  have hα := d.pos
  have hβ := d.cost
  refine hx.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hv x) (hb x) (by positivity : 0 ≤ 1+d.α))
    (by positivity : 0 ≤ (D+3)*d.B)).trans_eq ?_)
  rw [Real.mul_rpow hB.le (norm_nonneg _),← mul_assoc ((D+3)*d.B)]

end UniqueCFT.Rigidity
end
