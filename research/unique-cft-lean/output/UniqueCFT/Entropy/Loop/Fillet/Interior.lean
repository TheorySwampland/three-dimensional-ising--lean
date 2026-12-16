module

public import UniqueCFT.Entropy.Loop.Fillet.Platform
public import UniqueCFT.Entropy.Loop.ForceHalfDisk
public import UniqueCFT.Entropy.Repair.Motion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a wide flat portion of the platform both clipped sides contain
a half disk centered at the root. The one-sided increments of the two
clipped regions sum to a nonnegative number by finite exterior decay
and the complement identity for the symmetric pressure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory TwoSided Metric Real

variable {S : Finset Site → ℝ} {M l q h x y b K : ℝ}

theorem cut_between (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    {A B : Set ℂ} (ha : Window A) (hb : MeasurableSet B) (z : ℂ) :
    -pressure S (Bᶜ ∩ A) z ≤ cutPressure S A B z ∧
      cutPressure S A B z ≤ pressure S (B ∩ A) z := by
  have ht := pressure_antitone hs hm (clip_window ha hb).measurable
    (clip_window ha hb.compl).measurable.compl
    (show B ∩ A ⊆ (Bᶜ ∩ A)ᶜ from fun _ hz hw => hw.1 hz.1) z
  rw [pressure_compl] at ht
  rw [cutPressure,← finite_pressure hs hm he (clip_window ha hb),
    ← finite_pressure hs hm he (clip_window ha hb.compl)]
  constructor <;> linarith only [ht]

private theorem half_le {C : Set ℂ} (hs : Submodular S) (hm : SiteBound S M)
    (hc : MeasurableSet C) {z : ℂ} (a : Circle)
    (ht : ∀ w ∈ Step.halfDisk b, rotation a w + z ∈ C) :
    pressure S C z ≤ pressure S (Step.halfDisk b) 0 := by
  let D := (fun w => rotation a w + z) ⁻¹' C
  have hd : MeasurableSet D :=
    hc.preimage ((rotation a).continuous.measurable.add measurable_const)
  have hr := pressure_motion (A := D) (B := C) S a z (fun _ => Iff.rfl) 0
  rw [map_zero,zero_add] at hr
  rw [hr]
  exact pressure_antitone hs hm (Step.window_halfDisk b).measurable hd (fun w => ht w) 0

private theorem near_mem {w : ℂ} (hw : ‖w‖ < b) (hl : -l + b ≤ x) (hx : x ≤ -b)
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hh : y+b ≤ h) :
    w + Complex.mk x y ∈ W l q h ∧ (w + Complex.mk x y).re < 0 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hw)
  obtain ⟨h₃,h₄⟩ := abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt hw)
  simp only [W,mem_ofPred_eq,Complex.add_re,Complex.add_im,abs_lt]
  exact ⟨⟨by linarith only [hl,h₁],by linarith only [hx,hq,h₂],
    by linarith only [hh,hy,h₃],by linarith only [hh,h₄]⟩,
    by linarith only [hx,h₂]⟩

theorem P_interior (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hl : -l + b ≤ x) (hx : x ≤ -b) (hq : 0 ≤ q) (hy : 0 ≤ y) (hh : y+b ≤ h) :
    |P S l q h y x| ≤ pressure S (Step.halfDisk b) 0 := by
  have ht := cut_between hs hm he (window_W l q h) (measurable_platform l y)
    (Complex.mk x y)
  refine abs_le.mpr ⟨(neg_le_neg ?_).trans ht.1,ht.2.trans ?_⟩
  · refine half_le hs hm ((measurable_platform _ _).compl.inter (window_W _ _ _).measurable)
      (-1) ?_
    rintro w ⟨hw,hy'⟩
    have hi : w.im < 0 := hy'
    rw [mem_ball,dist_zero_right] at hw
    have hn : rotation (-1) w = -w := by simp [rotation_apply]
    rw [hn]
    have hk := near_mem (show ‖-w‖ < b by rwa [norm_neg]) hl hx hq hy hh
    refine ⟨?_,hk.1⟩
    intro h'
    simp only [platform,mem_ofPred_eq,Complex.add_im,Complex.neg_im] at h'
    exact h'.elim (fun h => by linarith only [h,hi,hy])
      (fun h => by linarith only [h.2.2,hi])
  · refine half_le hs hm ((measurable_platform _ _).inter (window_W _ _ _).measurable)
      1 ?_
    rintro w ⟨hw,hy'⟩
    have hi : w.im < 0 := hy'
    rw [mem_ball,dist_zero_right] at hw
    simp only [rotation_apply,Circle.coe_one,one_mul]
    have hk := near_mem hw hl hx hq hy hh
    exact ⟨.inr ⟨hk.1.1,hk.2,by rw [Complex.add_im]; exact add_lt_of_neg_left _ hi⟩,hk.1⟩

theorem small_half (hk : 0 ≤ K) (hb : Step.HalfBound S K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ pressure S (Step.halfDisk b) 0 ≤ ε := by
  let b := 1 + 2*K/ε
  have hp : 0 < b := by unfold b; positivity
  refine ⟨b,hp,(hb b hp).trans ?_⟩
  have hh : 1 + log (2+b) ≤ 2*(1+b) := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 2+b),hp]
  have hu : 2*K ≤ ε*(1+b) := by
    have hf : ε*b = ε+2*K := by unfold b; field_simp
    linarith only [hf,he]
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh hk).trans ((show K * (2 * (1+b)) =
    2*K*(1+b) by ring).le.trans ((mul_le_mul_of_nonneg_right hu
      (show 0 ≤ 1+b by positivity)).trans_eq (by ring)))

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
