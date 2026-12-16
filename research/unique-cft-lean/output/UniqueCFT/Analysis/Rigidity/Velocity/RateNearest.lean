module

public import UniqueCFT.Analysis.Rigidity.Velocity.RateCenter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Fitting a new point at the closest old point gives the same
velocity for all the old points. Neither the error bound nor the
choice of the new point requires a separation ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

variable {u : ℝ → ℝ} {C ε : ℝ}
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z v w t : E}

theorem nearest (h : Blend u C ε) (hε : 0 ≤ ε)
    (hxy : ‖(w-v) - ray u (y-x)‖ ≤ 2*ε*‖y-x‖)
    (hyz : ‖(t-w) - ray u (z-y)‖ ≤ 2*ε*‖z-y‖)
    (hd : ‖z-y‖ ≤ ‖z-x‖) :
    ‖(t-v) - ray u (z-x)‖ ≤ 8*ε*‖z-x‖ := by
  have hn := norm_nonneg (z-x)
  have h₁ : ‖y-x‖ ≤ 2*‖z-x‖ := by
    have hp := norm_sub_le_norm_sub_add_norm_sub y z x
    rw [norm_sub_rev y z] at hp
    linarith only [hp,hd]
  have hm : ‖z-x‖ ≤ 2*‖z-x‖ := by linarith only [hn]
  have ht := h.center_change hε h₁ (hd.trans hm) hm hxy
  rw [show t-w-ray u (z-y) = t-(w+ray u (z-y)) by abel] at hyz
  rw [show t-v-ray u (z-x) = t-(v+ray u (z-x)) by abel]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w+ray u (z-y)) _).trans
  linarith only [hyz,ht,mul_le_mul_of_nonneg_left h₁ hε,mul_le_mul_of_nonneg_left hd hε]

theorem simultaneous_fit [Fintype ι] [Nonempty ι] {p V : ι → E}
    {Q : E → Prop} (h : Blend u C ε) (hε : 0 ≤ ε)
    (hp : ∀ i j, ‖(V j-V i)-ray u (p j-p i)‖ ≤ 2*ε*‖p j-p i‖)
    (hq : ∀ i, ∃ t, Q t ∧ ‖(t-V i)-ray u (z-p i)‖ ≤ 2*ε*‖z-p i‖) :
    ∃ t, Q t ∧ ∀ i, ‖(t-V i)-ray u (z-p i)‖ ≤ 8*ε*‖z-p i‖ := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image
    (fun i => ‖z-p i‖) Finset.univ_nonempty
  obtain ⟨t,ht,hj'⟩ := hq j
  exact ⟨t,ht,fun i => h.nearest hε (hp i j) hj' (hj i (Finset.mem_univ _))⟩

end UniqueCFT.Rigidity.Velocity.Blend
end
