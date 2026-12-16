module

public import UniqueCFT.Geometry.Pulse.LineBoostCut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single boost, independent of the total length and the terminal
profile, places the finite inner probe and the lower rail on opposite
sides of the prescribed planar collar. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Filter

theorem line_boost {a D d : ℝ} (ha : 0 < a) (hD : 0 < D) (hd : 0 < d) :
    ∃ A H M r : ℝ, 0 < A ∧ 0 < H ∧ 0 < M ∧ 0 < r ∧
    ∀ᶠ L : ℝ in atTop, ∃ x y ℓ t : ℝ, 0 < ℓ ∧ 0 < t ∧ max ℓ t ≤ L ∧
      boost r '' develop (lineBox M (-D) (L-2*M) D) ⊆ develop (lineBox x y ℓ t) ∧
      ∀ j : Rails a L, (∀ b, a ≤ j.k b) → (∀ b, A ≤ b → b ≤ L-A → a+H ≤ j.k b) →
        boost r '' j.lower ⊆ develop ((closure
          (lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d)))ᶜ) := by
  let r := a/(a+4*d)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity : 0 < a+4*d)).mpr (by linarith)
  have hw : d < a/r := by
    unfold r
    rw [div_div_cancel₀ ha.ne']
    linarith only [ha,hd]
  let x := 1 + 2*(a/r)
  let t := D/r
  let M := x+t+1
  have hx : 0 < x := by unfold x; positivity
  have ht : 0 < t := div_pos hD hr
  have hm : x + D/r ≤ M := le_add_of_nonneg_right zero_le_one
  refine ⟨1,(a/r)/r,M,r,zero_lt_one,by positivity,by unfold M; positivity,hr,?_⟩
  filter_upwards [eventually_gt_atTop (2*x),eventually_ge_atTop t] with L hL hLt
  refine ⟨x,-t,L-2*x,t,sub_pos.mpr hL,ht,max_le (by linarith only [hx]) hLt,
    line_boost_box hD hr hr' hm L,?_⟩
  intro j hk hh
  exact line_boost_lower hr hw (mul_div_cancel₀ _ hr.ne').ge j hk hh t

end UniqueCFT.Geometry.Pulse
end
