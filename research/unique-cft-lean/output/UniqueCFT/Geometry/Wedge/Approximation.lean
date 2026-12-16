module

public import UniqueCFT.Geometry.Wedge.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted approximation by tents

At each transverse point a single tent touches a nonnegative continuous
profile from below up to the prescribed error. A finite maximum handles
a compact interval. Outside it only the subquadratic tail is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

/-- Uniform smallness compared with 1 + x² off large compact sets. -/
def Subquadratic (f : Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ |x| → |f x| ≤ ε * (1+x^2)

variable {f : Profile} {ε : ℝ}

theorem Subquadratic.of_bounded {M : ℝ} (h : ∀ x, |f x| ≤ M) : Subquadratic f := by
  intro ε he
  refine ⟨M/ε, fun x hx => (h x).trans ?_⟩
  have hz : |x| ≤ 1+x^2 := by nlinarith [sq_nonneg (|x|-1), sq_abs x]
  rw [mul_comm]
  exact (div_le_iff₀ he).mp (hx.trans hz)

theorem Subquadratic.neg (h : Subquadratic f) : Subquadratic (-f) := by
  intro ε he
  obtain ⟨R, hR⟩ := h ε he
  exact ⟨R, fun x hx => by simpa only [Pi.neg_apply, abs_neg] using hR x hx⟩

theorem Subquadratic.positive (h : Subquadratic f) : Subquadratic (fun x => max 0 (f x)) := by
  intro ε he
  obtain ⟨R, hR⟩ := h ε he
  refine ⟨R, fun x hx => ?_⟩
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by positivity) ((le_abs_self _).trans (hR x hx))

private theorem single_tent (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (he : 0 < ε) (z : ℝ) :
    ∃ g, Roof g ∧ g z = f z ∧ ∀ x, g x ≤ f x + ε := by
  obtain ⟨d, hd, hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := z)) ε he
  let k := (f z + 1)/d
  have hp : 0 < k := div_pos (by linarith [hn z]) hd
  refine ⟨tent z (f z) k, Roof.hat (hn z) hp, ?_, ?_⟩
  · simp [tent, max_eq_right (hn z)]
  intro x
  have hx := hn x
  refine max_le (by linarith) ?_
  rcases lt_or_ge |x-z| d with ht | ht
  · have h₁ := hh (x := x) (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h₁
    have hk := mul_nonneg hp.le (abs_nonneg (x-z))
    linarith [(abs_lt.mp h₁).1]
  · have hk : f z + 1 ≤ k * |x-z| := by
      have hm := mul_le_mul_of_nonneg_left ht hp.le
      simpa only [k, div_mul_cancel₀ _ hd.ne'] using hm
    linarith

private theorem finite_roof (g : ℝ → Profile) (hg : ∀ z, Roof (g z))
    (hn : ∀ x, 0 ≤ f x) (he : 0 < ε) (hu : ∀ z x, g z x ≤ f x + ε)
    (F : Finset ℝ) :
    ∃ r, Roof r ∧ (∀ x, r x ≤ f x + ε) ∧ ∀ z ∈ F, g z ≤ r := by
  induction F using Finset.induction_on with
  | empty =>
      exact ⟨0, Roof.zero, fun x => add_nonneg (hn x) he.le, by simp⟩
  | @insert z F _ ih =>
      obtain ⟨r, hr, h₁, h₂⟩ := ih
      refine ⟨_, Roof.join (hg z) hr, fun x => max_le (hu z x) (h₁ x), ?_⟩
      intro w hw x
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact le_max_left _ _
      · exact (h₂ _ hw x).trans (le_max_right _ _)

theorem Subquadratic.approx_positive (h : Subquadratic f) (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (he : 0 < ε) :
    ∃ r, Roof r ∧ ∀ x, |r x - f x| ≤ ε * (1+x^2) := by
  obtain ⟨R, hR⟩ := h ε he
  choose g hg hz hu using single_tent hc hn he
  let U (z : ℝ) := {x | f x < g z x + ε}
  have ho (z : ℝ) : IsOpen (U z) :=
    isOpen_lt hc ((hg z).continuous.add continuous_const)
  have hcover : Icc (-R) R ⊆ ⋃ z, U z := by
    intro x _
    apply mem_iUnion.mpr
    exact ⟨x, show f x < g x x + ε by rw [hz]; linarith⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U ho hcover
  obtain ⟨r, hr, h₁, h₂⟩ := finite_roof g hg hn he hu F
  refine ⟨r, hr, fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · rcases le_total R |x| with hx | hx
    · linarith only [hR x hx, le_abs_self (f x), hr.nonneg x]
    · obtain ⟨z, hw⟩ := mem_iUnion.mp (hF (abs_le.mp hx))
      obtain ⟨hz', hw⟩ := mem_iUnion.mp hw
      change f x < g z x + ε at hw
      linarith only [hw, h₂ z hz' x, mul_nonneg he.le (sq_nonneg x)]
  · linarith only [h₁ x, mul_nonneg he.le (sq_nonneg x)]

theorem Subquadratic.approx_signed (h : Subquadratic f) (hc : Continuous f)
    (he : 0 < ε) :
    ∃ u v, Roof u ∧ Roof v ∧ ∀ x, |(u-v) x - f x| ≤ ε * (1+x^2) := by
  obtain ⟨u, hu, hp⟩ := h.positive.approx_positive (continuous_const.max hc)
    (fun _ => le_max_left _ _) (half_pos he)
  obtain ⟨v, hv, hm⟩ := h.neg.positive.approx_positive (continuous_const.max hc.neg)
    (fun _ => le_max_left _ _) (half_pos he)
  refine ⟨u, v, hu, hv, fun x => ?_⟩
  have hi : (u-v) x - f x =
      (u x - max 0 (f x)) - (v x - max 0 ((-f) x)) := by
    simp only [Pi.sub_apply, Pi.neg_apply]
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx)]
      ring
    · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx)]
      ring
  rw [hi]
  exact (abs_sub _ _).trans ((add_le_add (hp x) (hm x)).trans_eq (by ring))

end UniqueCFT.Geometry.Wedge
end
