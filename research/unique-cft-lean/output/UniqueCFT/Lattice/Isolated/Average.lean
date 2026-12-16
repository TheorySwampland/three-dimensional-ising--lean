module

public import UniqueCFT.Lattice.Isolated.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-sided transfer of an entropy difference through a pair of
separated trials. The upper trial is used only at one finite radius
for each requested error. The positivity needed for averaging comes
from strong subadditivity of the original lattice entropy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep ContactTransfer
open Entropy.Isolated (eraseCost)
open QFTModel.Ising3D MeasureTheory Metric Set Filter

variable {ν : CriticalState} {N : ℕ → ℝ} {X A B : Set ℂ} {u v : ℝ}

/-- At an arbitrarily large but fixed physical cutoff the loss in the
excluded exterior is uniformly small in the mesh limit. -/
def SmallTail (ν : CriticalState) (N : ℕ → ℝ) (B : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, B ⊆ ball 0 L ∧ ∀ᵐ ω ∂law, ∀ᶠ n in atTop,
    planeEntropy ν (sites ω (magnify (N n) B)) +
      planeEntropy ν (sites ω (magnify (N n) (ball 0 L))) -
      planeEntropy ν (sites ω (magnify (N n) (ball 0 L)) \ sites ω (magnify (N n) B)) ≤ ε

theorem average_transfer (hN : Tendsto N atTop atTop)
    (ha : Window A) (hb : Window B) (hx : Window X) (hi : X ⊆ A) (hj : A ⊆ B)
    (ht : SmallTail ν N B)
    (hl : ∀ z : ℝ, z < u → ∀ᵐ ω ∂law, ∀ᶠ n in atTop, z < (innerPair X A N ω n).cost ν)
    (hr : ∀ L z : ℝ, v < z → ∀ᵐ ω ∂law, ∀ᶠ n in atTop,
      (pair (magnify (N n) X) (magnify (N n) (ball 0 L \ B)) ω).cost ν < z)
    {y : ℝ} (hy : y < u - v) :
    ∀ᶠ n in atTop, y < eraseCost (planeEntropy ν) (magnify (N n) A) (magnify (N n) X) -
      eraseCost (planeEntropy ν) (magnify (N n) B) (magnify (N n) X) := by
  let F (n : ℕ) : Circle × ℂ → ℝ :=
    if 0 < N n then frame ν (magnify (N n) A) (magnify (N n) B) (magnify (N n) X) else 0
  have hp := hN.eventually (eventually_gt_atTop 0)
  have hint (n) : Integrable (F n) law := by
    unfold F
    split
    · next hn => exact integrable_frame ν (ha.magnify hn) (hb.magnify hn) (hx.magnify hn)
    · exact integrable_zero _ _ _
  have hn : ∀ᶠ n in atTop, ∀ᵐ ω ∂law, 0 ≤ F n ω := by
    filter_upwards [hp] with n hn
    unfold F
    rw [ite_eq_left hn]
    exact ae_of_all _ (frame_nonneg ν (ha.magnify hn) (hb.magnify hn)
      (image_mono hi) (image_mono hj))
  have hpoint (z : ℝ) (hz : z < u - v) : ∀ᵐ ω ∂law, ∀ᶠ n in atTop, z < F n ω := by
    let ε := (u-v-z)/3
    have he : 0 < ε := div_pos (sub_pos.mpr hz) (by norm_num)
    obtain ⟨L,hL,hbound⟩ := ht ε he
    filter_upwards [hbound,hl (u-ε) (sub_lt_self u he),hr L (v+ε) (lt_add_of_pos_right v he)]
      with ω h1 h2 h3
    filter_upwards [hp,h1,h2,h3] with n hpn h1 h2 h3
    unfold F
    rw [ite_eq_left hpn]
    apply lt_of_lt_of_le _ (frame_bound ν hpn ha hb hi hj hL ω)
    have heq : z = (u-ε) - (v+ε) - ε := by unfold ε; ring
    linarith only [heq,h1,h2,h3]
  filter_upwards [hp,StripWindow.average_lower hint hn hpoint hy] with n hp hn
  unfold F at hn
  rwa [ite_eq_left hp,frame_average ν (ha.magnify hp) (hb.magnify hp) (hx.magnify hp)] at hn

end UniqueCFT.Isolated
end
