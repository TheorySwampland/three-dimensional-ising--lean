module

public import UniqueCFT.Entropy.Loop.TorqueToll
public import UniqueCFT.Entropy.Loop.TorqueDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Joint extraction of terminal slopes and heights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Real Filter TwoSided
open scoped Topology

def AllPanels (S : Finset Site → ℝ) : Prop :=
  ∀ K, 1 ≤ K → ∃ D, 0 ≤ D ∧ Panel.Budget S K D

structure Selected (b : Arm) (S : Finset Site → ℝ) (q L : ℕ → ℝ) : Prop where
  slopes : ∀ n, q n ∈ Ioo 0 1
  lengths : ∀ n, 0 < L n
  tilt : Tendsto q atTop (𝓝 0)
  long : Tendsto L atTop atTop
  negligible : Tendsto (fun n => b.toll S (L n) (q n) / L n) atTop (𝓝 0)

variable {S : Finset Site → ℝ} {M : ℝ}

theorem select_arms (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (hp : AllPanels S) (b c : Arm) :
    ∃ q L : ℕ → ℝ, Selected b S q L ∧ Selected c S q L := by
  obtain ⟨D,_,hd⟩ := hp _ b.chart.aperture_one
  obtain ⟨E,_,hf⟩ := hp _ c.chart.aperture_one
  let δ (n : ℕ) := ((n : ℝ)+1)⁻¹
  have ht' : Tendsto δ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hδ (n) : δ n ∈ Ioc 0 1 := by
    unfold δ
    exact ⟨by positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  have hu : Tendsto (fun y : ℝ => (D+E)*((1+log (2+y))/y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (log_ratio 1).const_mul (D+E)
  have hx (n : ℕ) : ∃ L : ℝ, (n:ℝ) < L ∧ ∃ q ∈ Ioo 0 (δ n),
      b.toll S L q ≤ δ n*L ∧ c.toll S L q ≤ δ n*L := by
    obtain ⟨L,hL,hl⟩ := ((eventually_gt_atTop (n:ℝ)).and (hu.eventually
      (eventually_lt_nhds (mul_pos (hδ n).1 (hδ n).1)))).exists
    have hL' : 0 < L := (Nat.cast_nonneg _).trans_lt hL
    rw [←mul_div_assoc,div_lt_iff₀ hL',mul_assoc] at hl
    exact ⟨L,hL,Arm.small_toll hs ht hm he hd hf (hδ n) hL' hl⟩
  choose L hL q hq hb hc using hx
  have hv (a : Arm) (ha : ∀ n, a.toll S (L n) (q n) ≤ δ n*L n) : Selected a S q L := by
    have hl (n) : 0 < L n := (Nat.cast_nonneg _).trans_lt (hL n)
    refine ⟨fun n => ⟨(hq n).1,(hq n).2.trans_le (hδ n).2⟩,hl,
      squeeze_zero (fun n => (hq n).1.le) (fun n => (hq n).2.le) ht',
      tendsto_atTop_mono (fun n => (hL n).le) tendsto_natCast_atTop_atTop,?_⟩
    exact squeeze_zero (fun n => div_nonneg (a.toll_nonneg hs hm he _ _) (hl n).le)
      (fun n => (div_le_iff₀ (hl n)).mpr (ha n)) ht'
  exact ⟨q,L,hv _ hb,hv _ hc⟩

end UniqueCFT.Entropy.Sweep.Flux
end
