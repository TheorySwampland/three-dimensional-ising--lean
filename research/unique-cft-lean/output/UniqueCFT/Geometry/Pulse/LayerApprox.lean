module

public import UniqueCFT.Geometry.Pulse.LayerRefine
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every single flat lift admits arbitrarily accurate approximations by
finite chains of narrow lifts. The prescribed padding and maximum
width are fixed before choosing the approximation tolerance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set Filter MeasureTheory
open scoped Topology

theorem Single.approximate {L β W P ε : ℝ} {f g : ℝ → ℝ}
    (h : Single L β f g) (hβ : 0 < β) (hW : 0 < W) (hP : 4 ≤ P)
    (hf : Lip f) (hg : Lip g) (hε : 0 < ε) :
    ∃ z, Lip z ∧ f ≤ z ∧ z ≤ g ∧ (∫ x, |g x-z x|) < ε ∧
      Relation.ReflTransGen (fun a b => Narrow L β W P a b ∧ Lip b ∧ b ≤ g) f z := by
  obtain ⟨c,a,b,hc,hs⟩ := h.flat
  obtain ⟨x,hx⟩ := h.changes
  have hx' := hc (subset_closure (show x ∈ {y | g y ≠ f y} from hx))
  have hab := hx'.1.trans hx'.2
  have hL : 0 < L := by
    have h₁ := (hs (Ioo_subset_Icc_self hx')).1
    exact h₁.1.trans h₁.2
  have hp : 0 < P := by linarith only [hP]
  let θ := min (1/4) (min (1/(128*P)) (W/(64*L)))
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ 1/4 := min_le_left _ _
  have h₁ : P*(64*θ) ≤ 1/2 := by
    have he : θ ≤ 1/(128*P) := min_le_of_right_le (min_le_left _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 128*P)).mp he]
  have h₂ : 64*θ*L ≤ W := by
    have he : θ ≤ W/(64*L) := min_le_of_right_le (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 64*L)).mp he]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1-θ by linarith only [hθ']) (sub_lt_self _ hθ)).const_mul β).mul_const (b-a)
  rw [mul_zero,zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
  obtain ⟨z,hz,hfz,hzg,he,hb,hd⟩ := subdivide hβ hP hθ hθ' h₁ h₂ hg n hab hf h.mono h.height hs
  refine ⟨z,hz,hfz,hzg,?_,hd⟩
  rw [substep_full hab.le (g := g) (z := z) ?_]
  · exact hb.trans_lt hn
  · intro y hy
    exact (he y hy).trans (not_ne_iff.mp fun hne => hy (hc (subset_closure hne.symm)))

end UniqueCFT.Geometry.Pulse.Layer
end
