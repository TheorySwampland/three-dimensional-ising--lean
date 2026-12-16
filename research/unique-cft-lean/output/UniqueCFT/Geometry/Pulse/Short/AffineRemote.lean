module

public import UniqueCFT.Geometry.Pulse.Short.Rest
public import UniqueCFT.Geometry.Wedge.Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Global Lipschitz profiles that need not vanish at infinity.
Two-sided clipping preserves both the flat interval and the strict
projection tests, with exact agreement on a growing interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set Filter
open scoped NNReal

structure AffineRemote (w : ℝ) (g : Profile) : Prop where
  pos : 0 < w
  slope : ∃ L : ℝ, 0 ≤ L ∧ Slope g L
  flat : ∀ x, |x| ≤ 3*w → g x = 0
  project : ∀ z : ℂ, |z.re| ≤ 2*w → |z.im| ≤ 2*w →
    ∀ x, g x ≠ 0 → spacelike (plane z) (0,x,g x)

variable {w L : ℝ} {f g : Profile}

theorem Remote.affine (h : Remote w g) : AffineRemote w g :=
  ⟨h.pos,h.slope,h.flat,h.project⟩

namespace AffineRemote

variable (h : AffineRemote w g)

include h

theorem continuous : Continuous g := by
  obtain ⟨L,hl,hs⟩ := h.slope
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L,hl⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (g x)]
  exact hs x y

theorem growth (hs : Slope g L) (x : ℝ) : |g x| ≤ L*|x| := by
  have hz := h.flat 0 (by rw [abs_zero]; linarith only [h.pos])
  simpa only [hz,sub_zero,zero_sub,abs_neg] using hs 0 x

theorem subquadratic : Subquadratic g := by
  obtain ⟨L,_,hs⟩ := h.slope
  intro ε he
  refine ⟨L/ε,fun x hx => (h.growth hs x).trans ?_⟩
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hx) (abs_nonneg x)
  rw [mul_right_comm _ ε |x|, ← sq, sq_abs] at hm
  linarith only [hm,he]

theorem smaller (hk : ∀ x, |f x| ≤ |g x|) (hs : ∃ L : ℝ, 0 ≤ L ∧ Slope f L) :
    AffineRemote w f := by
  have hz (x : ℝ) (hx : g x = 0) : f x = 0 := abs_nonpos_iff.mp
    ((hk x).trans_eq (by rw [hx,abs_zero]))
  refine ⟨h.pos,hs,fun x hx => hz x (h.flat x hx),?_⟩
  intro z ha hb x hx
  have hn := mt (hz x) hx
  have hl := h.project z ha hb x hn
  have hr := h.project ⟨z.re,-z.im⟩ ha (by simpa only [abs_neg]) x hn
  simp only [spacelike,plane,sub_zero] at hl hr ⊢
  have ht := (le_abs_self (z.im*f x)).trans (by
    rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _) :
      |z.im*f x| ≤ |z.im*g x|)
  rcases le_total 0 (z.im*g x) with hu|hu
  · rw [abs_of_nonneg hu] at ht
    linarith only [hl,ht]
  rw [abs_of_nonpos hu] at ht
  linarith only [hr,ht]

theorem positive : AffineRemote w (fun x => max 0 (g x)) := by
  obtain ⟨L,hl,hs⟩ := h.slope
  refine h.smaller (fun x => ?_) ⟨L,hl,fun x y => ?_⟩
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (le_abs_self _)
  · apply (abs_max_sub_max_le_max _ _ _ _).trans
    exact max_le (by rw [sub_self,abs_zero]; positivity) (hs x y)

theorem negative : AffineRemote w (fun x => min 0 (g x)) := by
  obtain ⟨L,hl,hs⟩ := h.slope
  refine h.smaller (fun x => ?_) ⟨L,hl,fun x y => ?_⟩
  · rcases le_total 0 (g x) with h₁|h₁
    · rw [min_eq_left h₁,abs_zero]
      exact abs_nonneg _
    · rw [min_eq_right h₁]
  · apply (abs_min_sub_min_le_max _ _ _ _).trans
    exact max_le (by rw [sub_self,abs_zero]; positivity) (hs x y)

omit h in
private theorem clipping {c a : ℝ} (hc : 0 ≤ c) :
    min 0 a ≤ max (-c) (min c a) ∧ max (-c) (min c a) ≤ max 0 a := by
  refine ⟨(le_min ((min_le_left _ _).trans hc) (min_le_right _ _)).trans (le_max_right _ _),?_⟩
  exact max_le ((neg_nonpos.mpr hc).trans (le_max_left _ _))
    ((min_le_right _ _).trans (le_max_right _ _))

omit h in
theorem clipped_abs {a b : ℝ} (hb : min 0 a ≤ b ∧ b ≤ max 0 a) : |b| ≤ |a| :=
  abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hb.1,
    hb.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

theorem clip (n : ℕ) :
    ∃ k, Remote w k ∧ (∀ x, min 0 (g x) ≤ k x ∧ k x ≤ max 0 (g x)) ∧
      ∀ x : ℝ, |x| ≤ n → k x = g x := by
  obtain ⟨L,hl,hs⟩ := h.slope
  let c := L*n
  have hc : 0 ≤ c := mul_nonneg hl (Nat.cast_nonneg _)
  let b := plateau c n
  let k := fun x => max (-(b x)) (min (b x) (g x))
  have hk (x : ℝ) : min 0 (g x) ≤ k x ∧ k x ≤ max 0 (g x) :=
    clipping (plateau.bounds hc _ x).1
  have hm : Slope k (max 1 L) := by
    intro x y
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
    · exact ((plateau.slope c n).neg x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (plateau.slope c n x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (hs x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hd := h.smaller (f := k) (fun x => clipped_abs (hk x))
    ⟨_,zero_le_one.trans (le_max_left _ _),hm⟩
  refine ⟨k,⟨⟨hd.continuous,⟨c+n+1,by positivity,?_⟩,hd.slope⟩,hd.pos,hd.flat,hd.project⟩,hk,?_⟩
  · intro x hx
    have he : b x = 0 := plateau.compact hc n x (by linarith only [hx])
    unfold k
    rw [he,neg_zero,max_eq_left (min_le_left _ _)]
  intro x hx
  have hb : b x = c := plateau.full hx
  obtain ⟨h₀,h₁⟩ := abs_le.mp ((h.growth hs x).trans (mul_le_mul_of_nonneg_left hx hl))
  unfold k
  rw [hb,min_eq_right h₁,max_eq_right h₀]

theorem truncate :
    ∃ k : ℕ → Profile, (∀ n, Remote w (k n)) ∧
      (∀ n x, min 0 (g x) ≤ k n x ∧ k n x ≤ max 0 (g x)) ∧
      (∀ (n : ℕ) (x : ℝ), |x| ≤ n → k n x = g x) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |k n x-g x| ≤ ε*(1+x^2) := by
  choose k hk h₁ h₂ using h.clip
  refine ⟨k,hk,h₁,h₂,fun ε he => ?_⟩
  obtain ⟨R,hR⟩ := h.subquadratic (ε/2) (half_pos he)
  obtain ⟨N,hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x
  rcases le_total |x| (n : ℝ) with hx|hx
  · rw [h₂ n _ hx,sub_self,abs_zero]
    positivity
  have hu := hR x (hN.le.trans ((Nat.cast_le.mpr hn).trans hx))
  exact (abs_sub _ _).trans (by linarith only [hu,clipped_abs (h₁ n x)])

end AffineRemote
end UniqueCFT.Geometry.Pulse.Short
end
