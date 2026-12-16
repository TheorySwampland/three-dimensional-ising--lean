module

public import UniqueCFT.Entropy.Repair.ExitBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The seventh active side is the negative section at the return
to the retained circular edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Real Set Metric Sweep.Anchor

variable {g : Bend} {R r N a β : ℝ}

theorem trap₄ (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a) (hβ : β ≤ a)
    (ht : g.T = N*(2*(R+r))) (hg : g.Opening β) (hi : N*R ∈ g.interval) (hRr : R ≤ 2*r) :
    g.Trap (g.T/128) (N*|-R|) (g.localAt (N*|-R|) ⁻¹'
      localSide (region (N*R) (N*r) a) N (p₄ R r a) (angle (n₄ a)) (-R) (-1)) := by
  have hp := patch_chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny
  have h₁ : N*|-R| ∈ g.interval := by rwa [abs_neg,abs_of_pos hR]
  have he : g.T = N*|-R| + N*|R+2*r| := by
    rw [ht,abs_neg,abs_of_pos hR,abs_of_pos (by linarith only [hR,hr] : 0 < R+2*r)]
    ring
  have hd : g.T ≤ 2*(chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny).T := by
    linarith only [hp.radius,ht,hp.inner]
  have hm : 2*(g.T/128) ≤ N*R := by linarith only [hi.1,g.total]
  have hm' : 2*(g.T/128) ≤ N*r := by
    linarith only [ht,mul_le_mul_of_nonneg_left hRr hn.le,hp.inner]
  rw [← hp.body_eq]
  have hA := (signed₃ hp ho).tail hn hβ h₁
  have hB := exit_ready hn hR hr hp hg hm hm'
  apply hA.trap (t := R+2*r) _ hg hd h₁ he (.inr ⟨neg_lt_zero.mpr hR,by linarith only [hR,hr]⟩)
  rw [neg_neg]
  exact hB

end UniqueCFT.Entropy.Repair
end
