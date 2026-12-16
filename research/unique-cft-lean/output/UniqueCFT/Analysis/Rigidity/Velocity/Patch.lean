module

public import UniqueCFT.Analysis.Rigidity.Velocity.Localize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! A whole family of separated local corrections costs just the
largest individual loss. There is no factor counting the corrections,
and the radii, locations and projection slopes may all differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} {x y u v : E} {L M m b K : ℝ}

theorem Increment.lower (h : Increment L m x y u v) (hb : b ≤ m) :
    Increment L b x y u v :=
  le_trans h (mul_le_mul_of_nonneg_right (sub_le_sub_left hb L) (norm_nonneg _))

theorem Increment.move {u' v' : E} (h : Increment L m x y u v)
    (hd : ‖v'-v‖ + ‖u'-u‖ ≤ K*‖y-x‖) : Increment L (m-K) x y u' v' := by
  unfold Increment
  rw [show v'-u'-L • (y-x) = v-u-L • (y-x) + ((v'-v) - (u'-u)) by module]
  exact (norm_add_le _ _).trans ((add_le_add h ((norm_sub_le _ _).trans hd)).trans_eq (by ring))

structure Patch (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  body : Body E
  center : E
  radius : ℝ
  width : ℝ
  pos : 0 < width
  slope : ℝ
  cap : ℝ
  cost : 0 ≤ cap

namespace Patch

variable (P : Patch E)

def extent := P.radius+P.width
def Active (x : E) := ‖x-P.center‖ < P.extent
def atPoint (x u : E) := P.body.localize P.slope P.center P.radius P.width P.cap x u
def Allowed (L M K : ℝ) := L ≤ P.slope ∧ P.slope ≤ M ∧ P.cap/P.width ≤ K

theorem outside (hx : ¬P.Active x) : P.atPoint x u = u :=
  P.body.localize_outside P.pos (not_lt.mp hx)

theorem inner (hx : ‖x-P.center‖ ≤ P.radius)
    (hu : ‖P.body.adjust P.slope x u-u‖ ≤ P.cap) :
    P.atPoint x u = P.body.adjust P.slope x u :=
  P.body.localize_inside P.pos hx hu

theorem displacement (hk : 0 ≤ K) (h : P.cap/P.width ≤ K) (hx : P.Active x) :
    ‖P.atPoint x u-u‖ ≤ K*(P.extent-‖x-P.center‖) := by
  have hw := (div_le_iff₀ P.pos).mp h
  have hh := cutoff_width (R := P.radius) (z := P.center) (x := x) P.pos (le_of_lt hx)
  refine (P.body.localize_bound P.slope P.center P.radius P.width P.cost x u).trans ?_
  refine (mul_le_mul_of_nonneg_left hw (cutoff_mem P.center P.radius P.width x).1).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh hk

theorem increment (h : Increment L m x y u v) (hp : P.Allowed L M K) :
    Increment M (m-K) x y (P.atPoint x u) (P.atPoint y v) :=
  ((P.body.localize_increment h hp.1 P.center P.radius P.pos P.cost).raise hp.2.1).lower
    (sub_le_sub_left hp.2.2 _)

variable {P} {W : ι → Patch E}

def Separated (W : ι → Patch E) : Prop :=
  ∀ i j, i ≠ j → (W i).extent + (W j).extent ≤ ‖(W j).center - (W i).center‖

theorem Separated.distance (h : Separated W) {i j : ι} (hij : i ≠ j) (x y : E) :
    ((W j).extent - ‖y-(W j).center‖) + ((W i).extent - ‖x-(W i).center‖) ≤ ‖y-x‖ := by
  have hu := norm_sub_le_norm_sub_add_norm_sub (W j).center y (W i).center
  rw [norm_sub_rev (W j).center y] at hu
  linarith only [h i j hij,hu,norm_sub_le_norm_sub_add_norm_sub y x (W i).center]

theorem Separated.unique (h : Separated W) {i j : ι}
    (hi : (W i).Active x) (hj : (W j).Active x) : i = j := by
  by_contra hij
  have he := h.distance hij x x
  rw [sub_self,norm_zero] at he
  unfold Active at hi hj
  linarith only [hi,hj,he]

def together (W : ι → Patch E) (x u : E) :=
  if h : ∃ i, (W i).Active x then (W h.choose).atPoint x u else u

theorem together_off (h : ¬∃ i, (W i).Active x) : together W x u = u := dite_eq_right h

theorem together_on (h : Separated W) {i : ι} (hi : (W i).Active x) :
    together W x u = (W i).atPoint x u := by
  have he : ∃ j, (W j).Active x := ⟨i,hi⟩
  rw [together,dite_eq_left he,h.unique he.choose_spec hi]

theorem together_increment (hs : Separated W) (hp : ∀ i, (W i).Allowed L M K)
    (hl : L ≤ M) (hk : 0 ≤ K) (h : Increment L m x y u v) :
    Increment M (m-K) x y (together W x u) (together W y v) := by
  by_cases hx : ∃ i, (W i).Active x
  · obtain ⟨i,hi⟩ := hx
    rw [together_on hs hi]
    by_cases hy : ∃ j, (W j).Active y
    · obtain ⟨j,hj⟩ := hy
      rw [together_on hs hj]
      by_cases hij : i = j
      · subst j
        exact (W i).increment h (hp _)
      apply (h.raise hl).move
      exact (add_le_add ((W j).displacement hk (hp _).2.2 hj)
        ((W i).displacement hk (hp _).2.2 hi)).trans
          (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hs.distance hij x y) hk)
    rw [together_off hy]
    simpa only [(W i).outside (x := y) (fun h' => hy ⟨i,h'⟩)] using (W i).increment h (hp _)
  rw [together_off hx]
  by_cases hy : ∃ j, (W j).Active y
  · obtain ⟨j,hj⟩ := hy
    rw [together_on hs hj]
    simpa only [(W j).outside (x := x) (fun h' => hx ⟨j,h'⟩)] using (W j).increment h (hp _)
  rw [together_off hy]
  exact (h.raise hl).weaken hk

end Patch
end UniqueCFT.Rigidity.Velocity
end
