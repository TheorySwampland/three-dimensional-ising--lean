module

public import UniqueCFT.Entropy.Pulse.Short.Stack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choice of a common smaller pair. The endpoint cutoff can be fixed
for a whole row of experiments, independently of its length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R : ℝ}
    {r : RailSchedule N Ω R} {v : Vacuum Ω} {G : ℝ → ℝ}
    {L m δ U C : ℝ} {n : ℕ} {i j : Rails.GuardedPair (2*R) L} {f : ℝ → ℝ}

theorem choose_width (hR : 0 < R) (n : ℕ) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2*R ∧ 2*δ ≤ m ∧ δ ≤ (2*R)/2^n ∧
      ∃ d : ℕ, δ = (2*R)/2^d := by
  let x := min (m/2) ((2*R)/2^n)
  have hx : 0 < x := lt_min (by positivity) (by positivity)
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2*R/x) (show (1:ℝ) < 2 by norm_num)
  have hu : (2*R)/2^d ≤ x := by
    rw [div_le_iff₀' (by positivity)]
    exact ((div_lt_iff₀ hx).mp hd).le
  have ht := hu.trans (min_le_right _ _)
  exact ⟨_,by positivity,ht.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num))),
    by linarith only [hu.trans (min_le_left _ _)],ht,d,rfl⟩

theorem choose_length (hR : 0 < 2*R) (n : ℕ) (L : ℝ) :
    ∃ k : ℕ, L ≤ (Geometry.Pulse.Short.gauge hR n k).reach := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L/((2*R)*2^n)) (show (1:ℝ) < 2 by norm_num)
  exact ⟨k,((div_lt_iff₀' (mul_pos hR (by positivity))).mp hk).le⟩

namespace Budget

/-- Reaching the bent pair and exposing a prescribed straight strip
can be done from the same smaller pair. -/
theorem compare (b : Budget r v G) (t : Tracks i.val (fraction n) m)
    (hu : 0 ≤ U) (hs : t.Slim U)
    (hg : j.val.g = fun _ => 0) (hk : j.val.k = fun _ => 2*R)
    {P : ℝ} (hp : 0 ≤ P) (hd : 0 < δ) (hδ : δ ≤ 2*R) (hm : 2*δ ≤ m)
    (hw : δ ≤ (2*R)/2^n) (he : ∃ d : ℕ, δ = (2*R)/2^d) :
    ∃ z, z ≤ j ∧ z ≤ i ∧
      ((r.windows L).family v).cost z i ≤ bill R G n L U (reserve (2*R) (fraction n) P) δ ∧
      ∀ x, 2*δ ≤ depth L x → 2*R+P ≤ z.val.k x := by
  obtain ⟨f,hf,ht,hb⟩ := hs
  obtain ⟨k,hN⟩ := choose_length i.val.pos n L
  have hc := (reserve_pos i.val.pos (fraction_pos n) hp).le
  exact ⟨t.settle hf hc hd k,t.below_flat hf hc hd hp rfl hδ hm hN hg hk,
    t.settle_le hf hc hd k,b.settled t hf hu ht hb hc hd hw he k,
    fun x hx => (t.flat_interior hf hc hd hp rfl hδ hN hx).2⟩

/-- A two-sided estimate for arbitrary straight-ended paths. -/
theorem absolute (b : Budget r v G) (t : Tracks i.val (fraction n) m)
    (hg : j.val.g = fun _ => 0) (hk : j.val.k = fun _ => 2*R)
    (hd : 0 < δ) (hδ : δ ≤ 2*R) (hm : 2*δ ≤ m)
    (hw : δ ≤ (2*R)/2^n) (he : ∃ d : ℕ, δ = (2*R)/2^d) :
    |((r.windows L).family v).signed j i| ≤
      bill R G n L L (reserve (2*R) (fraction n) 0) δ := by
  let F := (r.windows L).family v
  have hz (p q : Rails.GuardedPair (2*R) L) : 0 ≤ F.cost p q := ENNReal.toReal_nonneg
  refine abs_le.mpr ⟨?_,?_⟩
  · let u := flatTracks j hg hk (fraction_pos n) (fraction_le n) t.top.shoulder
    obtain ⟨f,hf,ht,hb⟩ := u.coarse
    obtain ⟨k,hN⟩ := choose_length j.val.pos n L
    have hc := (reserve_pos j.val.pos (fraction_pos n) (le_refl (0:ℝ))).le
    have hl := u.settle_le hf hc hd k
    rw [RailFamily.signed_eq _ v hl (t.reverse u hf hc hd rfl hδ hm hN hg hk)]
    exact (neg_le_neg (b.settled u hf i.val.length ht hb hc hd hw he k)).trans
      (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (hz _ _))
  · obtain ⟨z,hj,hi,hu,_⟩ := b.compare t i.val.length t.coarse hg hk le_rfl hd hδ hm hw he
    rw [RailFamily.signed_eq _ v hj hi]
    exact (sub_le_self _ (hz _ _)).trans hu

end Budget
end UniqueCFT.Entropy.Pulse.Short
end
