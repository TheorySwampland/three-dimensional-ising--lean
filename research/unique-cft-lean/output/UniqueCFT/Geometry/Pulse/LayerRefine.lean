module

public import UniqueCFT.Geometry.Pulse.LayerIntegral
public import UniqueCFT.Geometry.Pulse.LayerPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite binary subdivision in which each new edit is made on a
still untouched interval. The central shoulders shrink with the number
of remaining subdivisions. The integrated deficit therefore decreases
geometrically, even with fixed large separation between edits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set MeasureTheory

variable {L β W P a b c θ : ℝ} {f g : ℝ → ℝ}

private theorem reduced_error {z : ℝ → ℝ}
    (h₁ : f ≤ z) (h₂ : z ≤ g) (hb : ∀ x, g x ≤ f x + β) (x : ℝ) : |g x-z x| ≤ β := by
  rw [abs_of_nonneg (sub_nonneg.mpr (h₂ x))]
  linarith only [h₁ x,hb x]

theorem subdivide (hβ : 0 < β) (hP : 4 ≤ P)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/4) (hp : P*(64*θ) ≤ 1/2) (hw : 64*θ*L ≤ W)
    (hg : Lip g) (n : ℕ) (hab : a < b) (hf : Lip f) (hm : f ≤ g)
    (hb : ∀ x, g x ≤ f x + β) (hs : Icc a b ⊆ Ioo 0 L ∩ {x | f x = c}) :
    ∃ z, Lip z ∧ f ≤ z ∧ z ≤ g ∧ (∀ x, x ∉ Ioo a b → z x = f x) ∧
      (∫ x in a..b, |g x-z x|) ≤ β * (1-θ)^n * (b-a) ∧
      Relation.ReflTransGen (fun f' g' => Narrow L β W P f' g' ∧ Lip g' ∧ g' ≤ g) f z := by
  induction n generalizing a b f with
  | zero =>
    refine ⟨f,hf,le_rfl,hm,fun _ _ => rfl,?_,.refl⟩
    simpa only [pow_zero,mul_one] using substep_base hab.le hg hf (fun x _ =>
      reduced_error le_rfl hm hb x)
  | succ n ih =>
    let y := (a+b)/2
    let t := θ*(b-a)
    let d := (1-θ)^n * t / 2
    let l := y-t
    let s := y+t
    have hD := sub_pos.mpr hab
    have ht : 0 < t := mul_pos hθ hD
    have hq : 0 < 1-θ := by linarith only [hθ']
    have hd : 0 < d := by unfold d; positivity
    have hd' : d ≤ t/2 := div_le_div_of_nonneg_right
      (mul_le_of_le_one_left ht.le (pow_le_one₀ hq.le (sub_le_self _ hθ.le))) zero_le_two
    have ht' : t ≤ (b-a)/4 := by
      linarith only [mul_le_mul_of_nonneg_right hθ' hD.le]
    have hal : a < l := by unfold l y; linarith only [ht',hab]
    have hsb : s < b := by unfold s y; linarith only [ht',hab]
    have hls : l < s := by unfold l s; linarith only [ht]
    have hmid : l+d ≤ s-d := by unfold l s; linarith only [ht,hd']
    have hlen : b-a ≤ L := by
      have hx := (hs (left_mem_Icc.mpr hab.le)).1.1
      have hz := (hs (right_mem_Icc.mpr hab.le)).1.2
      linarith only [hx,hz]
    have hw' : 64*t ≤ W := by
      rw [show 64*t = 64*θ*(b-a) by unfold t; ring]
      exact (mul_le_mul_of_nonneg_left hlen (by positivity)).trans hw
    have hp' : P*(64*t) ≤ (b-a)/2 := by
      rw [show P*(64*t) = P*(64*θ)*(b-a) by unfold t; ring]
      linarith only [mul_le_mul_of_nonneg_right hp hD.le]
    obtain ⟨u,hu,hfu,hug,heu,hmu,h₀⟩ := peak hβ hP ht hd hw' hp' hf hg hm hb hs
    have he₁ (x : ℝ) (hx : x ≤ l) : u x = f x :=
      heu x (fun h => hx.not_gt h.1)
    have he₂ (x : ℝ) (hx : s ≤ x) : u x = f x :=
      heu x (fun h => hx.not_gt h.2)
    have hleft : Icc a l ⊆ Ioo 0 L ∩ {x | u x = c} := by
      intro x hx
      have h := hs (show x ∈ Icc a b from ⟨hx.1,hx.2.trans (hls.trans hsb).le⟩)
      exact ⟨h.1,(he₁ x hx.2).trans h.2⟩
    obtain ⟨v,hv,huv,hvg,hev,hv',h₁⟩ := ih hal hu hug
      (fun x => (hb x).trans (add_le_add_left (hfu x) _)) hleft
    have hfv := hfu.trans huv
    have hright : Icc s b ⊆ Ioo 0 L ∩ {x | v x = c} := by
      intro x hx
      have h := hs (show x ∈ Icc a b from ⟨(hal.trans hls).le.trans hx.1,hx.2⟩)
      exact ⟨h.1,(hev x (fun k => k.2.not_ge (hls.le.trans hx.1))).trans
        ((he₂ x hx.1).trans h.2)⟩
    obtain ⟨z,hz,hvz,hzg,hez,hz',h₂⟩ := ih hsb hv hvg
      (fun x => (hb x).trans (add_le_add_left (hfv x) _)) hright
    have hfz := hfv.trans hvz
    refine ⟨z,hz,hfz,hzg,?_,?_,(h₀.trans h₁).trans h₂⟩
    · intro x hx
      exact (hez x (fun h => hx ⟨(hal.trans hls).trans h.1,h.2⟩)).trans
        ((hev x (fun h => hx ⟨h.1,h.2.trans (hls.trans hsb)⟩)).trans
          (heu x (fun h => hx ⟨hal.trans h.1,h.2.trans hsb⟩)))
    have h₃ : ∀ x ∈ Icc (l+d) (s-d), z x = g x := by
      intro x hx
      have hl : l < x := (lt_add_of_pos_right _ hd).trans_le hx.1
      have hr : x < s := hx.2.trans_lt (sub_lt_self _ hd)
      exact (hez x (fun h => hr.not_gt h.1)).trans
        ((hev x (fun h => hl.not_gt h.2)).trans (hmu x hx))
    have h₄ : (∫ x in a..l, |g x-z x|) ≤ β*(1-θ)^n*(l-a) := by
      refine le_trans (le_of_eq ?_) hv'
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hal.le]
      intro x hx
      exact congrArg (fun y => |g x-y|) (hez x (fun h => h.1.not_ge (hx.2.trans hls.le)))
    refine (substep_error hal.le (le_add_of_nonneg_right hd.le) hmid
      (sub_le_self _ hd.le) hsb.le hg hz (fun x _ => reduced_error hfz hzg hb x) h₃ h₄ hz').trans_eq ?_
    unfold d l s y t
    rw [pow_succ]
    ring

end UniqueCFT.Geometry.Pulse.Layer
end
