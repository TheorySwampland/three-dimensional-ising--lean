module

public import UniqueCFT.Entropy.Pressure.Approximation.Score
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two suprema give continuity of the vector-state resolvent,
including at singular states. The spectral parameter may vary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open Filter Set PulseWord.Algebra
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Ω : H)
    {l : Filter ι} {f : ι → H} {r : ι → ℝ} {ξ : H} {t : ℝ}

theorem balance_scaled (ξ : H) (ht : 0 < t) :
    t * (‖ξ‖^2 - t * value M Ω ξ t) = complement M Ω ξ t := by
  rw [← balance M Ω ξ ht, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

theorem value_tendsto (hf : Tendsto f l (𝓝 ξ)) (hr : Tendsto r l (𝓝 t))
    (ht : 0 < t) :
    Tendsto (fun i => value M Ω (f i) (r i)) l (𝓝 (value M Ω ξ t)) := by
  have hp := hr.eventually (lt_mem_nhds ht)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    rw [value_eq] at hb
    obtain ⟨X,hX⟩ := exists_lt_of_lt_ciSup hb
    have hx := (X.val.continuous.tendsto _).comp hf
    have hv : Tendsto (fun i => direct M Ω (f i) (r i) X) l (𝓝 (direct M Ω ξ t X)) :=
      ((Complex.continuous_re.continuousAt.tendsto.comp (hf.inner hx)).const_mul 2).sub
        ((hr.mul (hx.norm.pow 2)).add tendsto_const_nhds)
    filter_upwards [hp,hv.eventually (lt_mem_nhds hX)] with i hi h
    exact h.trans_le (direct_le _ _ _ hi X)
  · intro b hb
    have hm : t * (‖ξ‖^2 - t*b) < complement M Ω ξ t := by
      rw [← balance_scaled M Ω ξ ht]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left hb ht) _) ht
    unfold complement at hm
    obtain ⟨Y,hY⟩ := exists_lt_of_lt_ciSup hm
    have hx := (Y.val.adjoint.continuous.tendsto _).comp hf
    have hu : Tendsto (fun i => r i * (‖f i‖^2 - r i*b)) l (𝓝 (t * (‖ξ‖^2 - t*b))) :=
      hr.mul ((hf.norm.pow 2).sub (hr.mul_const _))
    have hv : Tendsto (fun i => reciprocal M Ω (f i) (r i) Y) l (𝓝 (reciprocal M Ω ξ t Y)) :=
      ((Complex.continuous_re.continuousAt.tendsto.comp
        (hf.inner (tendsto_const_nhds (x := Y.val (source Ω))))).const_mul 2).sub
        (((hr.inv₀ ht.ne').mul_const _).add (hx.norm.pow 2))
    filter_upwards [hp,hu.eventually_lt hv hY] with i hi h
    have he := h.trans_le (reciprocal_le M Ω (f i) hi Y)
    rw [← balance_scaled M Ω (f i) hi] at he
    have h₁ := lt_of_mul_lt_mul_left he hi.le
    apply lt_of_mul_lt_mul_left _ hi.le
    linarith only [h₁]

theorem value_continuousOn (ξ : H) : ContinuousOn (value M Ω ξ) (Ioi 0) :=
  fun _ ht => value_tendsto M Ω tendsto_const_nhds nhdsWithin_le_nhds ht

theorem integrand_continuousOn (ξ : H) :
    ContinuousOn (Kosaki.integrand (value M Ω ξ)) (Ioi 0) :=
  (value_continuousOn M Ω ξ).sub (continuousOn_const.div
    (continuousOn_const.add continuousOn_id) fun _ ht => (add_pos one_pos ht).ne')

end UniqueCFT.Entropy.Pressure.Approximation
end
