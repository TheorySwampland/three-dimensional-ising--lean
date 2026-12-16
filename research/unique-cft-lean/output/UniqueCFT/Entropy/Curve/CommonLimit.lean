module

public import UniqueCFT.Entropy.Curve.Common
import Mathlib.Tactic.Linarith

/-! Approximation from above by separated readings. An upper cost is
only a finite real number majorizing all eventual readings up to an
arbitrarily small error. Its nonnegativity need not be proved first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Filter PulseWord.Algebra
open scoped ENNReal Topology

def UpperReading (f : ℕ → ℝ) (a : ℝ≥0∞) : Prop :=
  ∃ x : ℝ, ENNReal.ofReal x ≤ a ∧ ∀ y > x, ∀ᶠ n in atTop, f n < y

variable {a b c : ℝ≥0∞} {f g h : ℕ → ℝ}

theorem LowerCost.bound (hf : LowerCost f a) {x : ℝ} (h : ∀ᶠ n in atTop, f n ≤ x) :
    a ≤ ENNReal.ofReal x := by
  by_contra! hlt
  obtain ⟨n,hn,he⟩ := ((eventually_lt_of_lt_liminf (hlt.trans_le hf.lower)).and h).exists
  exact hn.not_ge (ENNReal.ofReal_le_ofReal he)

theorem LowerCost.of_cut (hf : LowerCost f a) (hcut : ∀ ε : ℝ, 0 < ε →
    ∃ (g h : ℕ → ℝ) (b c : ℝ≥0∞), UpperReading g b ∧ LowerCost h c ∧ b ≤ c + a ∧
      ∀ᶠ n in atTop, |f n - g n| ≤ ε ∧ h n ≤ ε) : Converges f a := by
  have ha : a ≠ ⊤ := by
    obtain ⟨g,_,_,_,⟨x,_,hx⟩,_,_,ht⟩ := hcut 1 zero_lt_one
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := x+2))
    apply hf.bound
    filter_upwards [ht,hx (x+1) (lt_add_of_pos_right _ zero_lt_one)] with n hn hn'
    linarith only [hn',(abs_le.mp hn.1).2]
  refine ⟨ha,tendsto_order.mpr ⟨fun _ hy => hf.eventually_lt ha hy,?_⟩⟩
  intro y hy
  let ε := (y-a.toReal)/4
  have he : 0 < ε := div_pos (sub_pos.mpr hy) (by norm_num)
  obtain ⟨g,h,b,c,⟨x,hx,hx'⟩,hc,hb,ht⟩ := hcut ε he
  have hc' := hc.bound (ht.mono fun _ hn => hn.2)
  have hu := hx.trans (hb.trans (add_le_add_left hc' a))
  rw [← ENNReal.ofReal_toReal ha,← ENNReal.ofReal_add he.le ENNReal.toReal_nonneg] at hu
  have hx'' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg he.le ENNReal.toReal_nonneg)).mp hu
  filter_upwards [ht,hx' (x+ε) (lt_add_of_pos_right _ he)] with n hn hn'
  unfold ε at hn hn' hx''
  linarith only [hn',(abs_le.mp hn.1).2,hx'',hy]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X Y : VonNeumannAlgebra H}

theorem charge_record_le (hΩ : ‖Ω‖ = 1) (ha : Apart (join P Y) X) (hi : Q ≤ P) :
    chargeAt Ω Q (join Q Y) X ≤ chargeAt Ω Q P X + chargeAt Ω P (join P Y) X := by
  apply le_trans _ (chargeAt_subadditive hΩ ha hi (le_join_left _ _))
  apply chargeAt_le
  intro F hf hx
  apply le_trans _ (change_le hf hx Ω Q (join P Y))
  exact ENNReal.ofReal_mono (sub_le_sub (hf.mutual_mono hΩ (join_mono hi le_rfl)
    (ha.symm.mono hx le_rfl)) le_rfl)

end UniqueCFT.Entropy.Sweep.Curve
end
