module

public import UniqueCFT.Geometry.Wedge.Coordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approaching a null cut on spacelike planes

The slope parameter t is the inverse square of the boost factor. A uniform
error e in the height and a translation of size O(t) suffice on both sides.
The bounds use the Lipschitz constant of the limiting profile only.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

/-- A uniform Lipschitz bound written in the transverse coordinate. -/
def Slope (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ x y, |f y - f x| ≤ L * |x - y|

theorem Slope.neg {f : ℝ → ℝ} {L : ℝ} (h : Slope f L) : Slope (-f) L := by
  intro x y
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (f x) (f y)] using h x y

/-- Completing the square in the transverse displacement. -/
theorem Slope.envelope {f : ℝ → ℝ} {L q : ℝ} (h : Slope f L) (hq : 0 < q) (x y : ℝ) :
    f y ≤ f x + L^2 * q / 4 + (x - y)^2 / q := by
  have h₁ := le_trans (le_abs_self _) (h x y)
  have h₂ : L * |x - y| - L^2 * q / 4 ≤ (x - y)^2 / q := by
    apply (le_div_iff₀ hq).mpr
    have hs := sq_nonneg (2 * |x - y| - L * q)
    nlinarith only [hs, sq_abs (x - y)]
  linarith

theorem mem_region_of_height {f : ℝ → ℝ} {p : Point} {L : ℝ}
    (hf : Continuous f) (h : Slope f L) (hp : 0 < p.1)
    (hv : f p.2.1 + L^2 * p.1 / 4 < p.2.2) : p ∈ region f := by
  let S : Set Point := {x | 0 < x.1 ∧ f x.2.1 + L^2 * x.1 / 4 < x.2.2}
  have ho : IsOpen S := by
    exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt
      ((hf.comp (continuous_fst.comp continuous_snd)).add
        ((continuous_const.mul continuous_fst).div_const 4))
      (continuous_snd.comp continuous_snd))
  refine interior_maximal ?_ ho (show p ∈ S from ⟨hp, hv⟩)
  intro x hx
  refine ⟨hx.1, fun y => le_trans (h.envelope hx.1 x.2.1 y) ?_⟩
  exact add_le_add_left hx.2.le _

theorem mem_region_of_bound {f : ℝ → ℝ} {p : Point} {M : ℝ}
    (hf : ∀ y, f y ≤ M) (hp : 0 < p.1) (hv : M < p.2.2) : p ∈ region f := by
  have ho : IsOpen {x : Point | 0 < x.1 ∧ M < x.2.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  refine interior_maximal ?_ ho (show p ∈ _ from ⟨hp, hv⟩)
  intro x hx
  exact ⟨hx.1, fun y => (hf y).trans (hx.2.le.trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hx.1.le)))⟩

def upperSlice (t : ℝ) (g : ℝ → ℝ) : Set Point :=
  {p | p.1 = t * p.2.2 ∧ g p.2.1 < p.2.2}

def lowerSlice (t : ℝ) (g : ℝ → ℝ) : Set Point :=
  {p | p.1 = t * p.2.2 ∧ p.2.2 < g p.2.1}

def shifted (a : Point) (S : Set Point) : Set Point := {p | p + a ∈ S}

def rise (L M t e : ℝ) : ℝ := e + (1 + L^2) * (2 * M * t)

def upperShift (L M t e : ℝ) : Point := (0, 0, rise L M t e)

def lowerShift (L M t e : ℝ) : Point := (-(2 * M * t), 0, -rise L M t e)

variable {f g : ℝ → ℝ} {L M t e : ℝ}

/-- Data at a single resolution. The transverse mesh can be irregular. -/
structure Approx (f g : ℝ → ℝ) (M t e : ℝ) : Prop where
  pos : 0 < t
  bound : 0 < M
  nonneg : 0 ≤ e
  target : ∀ x, f x ∈ Icc (0 : ℝ) M
  sample : ∀ x, g x ∈ Icc (0 : ℝ) M
  error : ∀ x, |g x - f x| ≤ e

private theorem rise_pos (h : Approx f g M t e) (L : ℝ) : 0 < rise L M t e :=
  add_pos_of_nonneg_of_pos h.nonneg
    (mul_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
      (mul_pos (mul_pos zero_lt_two h.bound) h.pos))

private theorem rise_bound (h : Approx f g M t e) {q : ℝ} (hq : q ≤ 2 * M * t) :
    e + L^2 * q / 4 ≤ rise L M t e := by
  have ht := mul_pos (mul_pos zero_lt_two h.bound) h.pos
  have h₁ := mul_le_mul_of_nonneg_left hq (sq_nonneg L)
  have h₂ := mul_nonneg (sq_nonneg L) ht.le
  unfold rise
  linarith

theorem Approx.upper (h : Approx f g M t e) (hc : Continuous f) (hs : Slope f L) :
    upperSlice t g ⊆ shifted (upperShift L M t e) (region f) := by
  rintro p ⟨hp, hv⟩
  have hq : 0 < p.1 := hp.symm ▸ mul_pos h.pos ((h.sample p.2.1).1.trans_lt hv)
  change (p.1 + 0, p.2.1 + 0, p.2.2 + rise L M t e) ∈ region f
  simp only [add_zero]
  rcases lt_or_ge M p.2.2 with hM | hM
  · exact mem_region_of_bound (fun y => (h.target y).2) hq
      (hM.trans (lt_add_of_pos_right _ (rise_pos h L)))
  · have hqt : p.1 ≤ 2 * M * t := by
      have he := mul_le_mul_of_nonneg_left hM h.pos.le
      nlinarith only [hp, he, mul_pos h.pos h.bound]
    refine mem_region_of_height hc hs hq ?_
    dsimp
    linarith only [(abs_le.mp (h.error p.2.1)).1, hv, rise_bound (L := L) h hqt]

theorem Approx.lower (h : Approx f g M t e) (hc : Continuous f) (hs : Slope f L) :
    lowerSlice t g ⊆ shifted (lowerShift L M t e) (opposite f) := by
  rintro p ⟨hp, hv⟩
  have hM := hv.trans_le (h.sample p.2.1).2
  have hq : 0 < 2 * M * t - p.1 := by
    nlinarith only [hp, mul_lt_mul_of_pos_left hM h.pos, mul_pos h.pos h.bound]
  change (-(p.1 + -(2 * M * t)), p.2.1 + 0, -(p.2.2 + -rise L M t e)) ∈ region (-f)
  rw [show -(p.1 + -(2 * M * t)) = 2 * M * t - p.1 by ring, add_zero]
  rcases lt_or_ge p.2.2 0 with hz | hz
  · refine mem_region_of_bound (M := 0) (fun y => neg_nonpos.mpr (h.target y).1) hq ?_
    dsimp
    linarith only [hz, rise_pos h L]
  · have hqt : 2 * M * t - p.1 ≤ 2 * M * t := sub_le_self _ (hp.symm ▸ mul_nonneg h.pos.le hz)
    apply mem_region_of_height hc.neg hs.neg hq
    dsimp
    linarith only [(abs_le.mp (h.error p.2.1)).2, hv, rise_bound (L := L) h hqt]

end UniqueCFT.Geometry.Wedge
end
