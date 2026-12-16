module

public import UniqueCFT.Entropy.Pulse.Short.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized interior payment remains while all endpoint
payments vanish. Only the lower payment uses the straight strip
rate. The chosen length threshold is uniform over the packet layout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R : ℝ}
    {r : RailSchedule N Ω R} {v : Vacuum Ω} {G : ℝ → ℝ}
    {L m δ U C : ℝ} {n : ℕ} {i j : Rails.GuardedPair (2*R) L} {f : ℝ → ℝ}

open Filter
open scoped Topology

namespace Budget

theorem bill_tendsto (b : Budget r v G) (hR : 0 < R) (n : ℕ) (C δ : ℝ) :
    Tendsto (fun L : ℝ => bill R G n L (4*fraction n*L) C δ / L) atTop
      (𝓝 (error R G n)) := by
  have ht := (tendsto_const_nhds (x := error R G n)).add
    ((b.tail_tendsto hR n).const_mul ((128+192*C)/fraction n))
  have hu := ht.add ((tendsto_const_nhds (x := endFee R G n C δ)).div_atTop
    (show Tendsto (fun L : ℝ => L) atTop atTop from tendsto_id))
  rw [mul_zero,add_zero,add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  rw [bill,b.total_error hR n,add_div _ _ L,add_div _ _ L,mul_div_cancel_right₀ _ hl.ne',
    mul_div_assoc]

variable {z η : ℝ}

/-- The two measured costs on the same schedule, at every sufficiently
large physical length. -/
theorem recover (b : Budget r v G) (l : Line r v z) (hR : 0 < R)
    (n : ℕ) (hm : 0 < m) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (i j : Rails.GuardedPair (2*R) L)
      (t : Tracks i.val (fraction n) m), t.Slim (4*fraction n*L) →
      j.val.g = (fun _ => 0) → j.val.k = (fun _ => 2*R) →
      ∃ u d : ℝ, (∃ w, w ≤ j ∧ w ≤ i ∧ ((r.windows L).family v).cost w i ≤ u ∧
        d ≤ ((r.windows L).family v).cost w j) ∧ (u-d)/L ≤ -z + error R G n + η := by
  obtain ⟨A,P,L₀,hA,hP,hl⟩ := l (η/2) (half_pos hη)
  obtain ⟨δ,hd,hδ,hw,hu,he⟩ := choose_width hR n (lt_min hm hA)
  obtain ⟨hm',hA'⟩ := le_min_iff.mp hw
  let C := reserve (2*R) (fraction n) P
  have hc := (b.bill_tendsto hR n C δ).eventually_le_const
    (lt_add_of_pos_right (error R G n) (half_pos hη))
  filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop (0:ℝ),hc] with L hL h₀ h₁
  intro i j t ht hg hk
  have hs := fraction_pos n
  obtain ⟨w,hj,hi,h₂,h₃⟩ := b.compare t (by positivity) ht hg hk hP.le hd hδ hm' hu he
  have hb := hl L hL j w hg hk hj (fun x hx hy =>
    h₃ x (hA'.trans (le_min hx (by linarith only [hy]))))
  refine ⟨_,_,⟨w,hj,hi,h₂,hb⟩,?_⟩
  rw [sub_div,mul_div_cancel_right₀ _ h₀.ne']
  dsimp only [C] at h₁
  linarith only [h₁]

end Budget
end UniqueCFT.Entropy.Pulse.Short
end
