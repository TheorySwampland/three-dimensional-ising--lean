module

public import UniqueCFT.Lattice.Report.Speed.Slope
public import UniqueCFT.Lattice.Report.Speed.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise control of the successive changes, including all newly
introduced cells. Multiplication by the whole volume preserves the
geometric estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open Filter QFTModel.Ising3D
open scoped Classical

theorem padded_change {I : Type} [DecidableEq I] {J K S : Finset I} {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hJ : J ⊆ K) (hS : S ⊆ J) (f g : I → ℝ)
    (hi : ∀ i ∈ S, dist (g i) (f i) ≤ 2*e) (hf : ∀ i ∉ S, |f i| ≤ d)
    (hg : ∀ i ∉ S, |g i| ≤ e) (i : I) :
    |(if i ∈ K then g i else 0) - (if i ∈ J then f i else 0)| ≤ 2*(d+e) := by
  by_cases hs : i ∈ S
  · rw [ite_eq_left (hJ (hS hs)),ite_eq_left (hS hs),← Real.dist_eq]
    exact (hi i hs).trans (by linarith only [hd])
  have hu : |if i ∈ K then g i else 0| ≤ e := by
    split
    · exact hg i hs
    · rwa [abs_zero]
  have hv : |if i ∈ J then f i else 0| ≤ d := by
    split
    · exact hf i hs
    · rwa [abs_zero]
  exact ((abs_sub _ _).trans (add_le_add hu hv)).trans (by linarith only [hd,he])

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s r j : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {W : Allowed P s} {Y : Allowed P (s*n)}
    {h : Space P.menu.A} {B : ℝ}

theorem common_bound (D : Step P n w a) (u : Space P.menu.A) (hu : u ∈ P.region w)
    (v : Space P.menu.A) :
    ∃ B > (0:ℝ), 4*(w.cost * ‖v‖) ≤ B ∧ ∀ x k z, |D.response x u v k z| ≤ B := by
  obtain ⟨C,hC,hc⟩ := D.logLetter_bound
  have hw := w.cost_pos
  refine ⟨1+(4*w.cost+C)*‖v‖,by positivity,?_,?_⟩
  · linarith only [mul_nonneg hC (norm_nonneg v)]
  intro x k z
  exact (D.response_bound x u v hc hu k z).trans
    (by linarith only [mul_nonneg hw.le (norm_nonneg v)])

theorem volume_change {L c : ℝ} (hc : 0 ≤ c)
    (hl : L ≤ ((input n j).card:ℝ) + (box j).card)
    (h : c ≤ 2*(B * expense P w r (8*r) + B * expense P w r j)) (hL : 0 ≤ L) :
    L*c ≤ B * bill P w n r j :=
  (mul_le_mul hl h hc (hL.trans hl)).trans_eq (by unfold bill; ring)

namespace Realized

variable (hy : D.Realized W Y) (hn : 32 ≤ n) (hr : 1 ≤ r) (hj : 8*r ≤ j)
    (hp : 0 < B) (hb : 4*(w.cost * ‖h‖) ≤ B)
    (hc : ∀ x k z, |D.response x (W.radial w a) h k z| ≤ B)

include hy hn hr hj hp hb in
theorem micro_change (x : Site → P.menu.A) (i : Site) :
    ((input n j).card:ℝ) *
      |(if i ∈ input n j then D.microGap j x (W.radial w a) h i else 0) -
       (if i ∈ input n (8*r) then D.microGap (8*r) x (W.radial w a) h i else 0)| ≤
        B * bill P w n r j := by
  apply volume_change (abs_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _)) _
    (Nat.cast_nonneg _)
  refine padded_change (mul_nonneg hp.le (expense_nonneg _ _ _ _))
    (mul_nonneg hp.le (expense_nonneg _ _ _ _))
    (box_sub (Nat.mul_le_mul_left n (Nat.add_le_add_right hj 2)))
    (Zone.near_subset hn hr le_rfl) _ _ ?_
    (fun _ hi => hy.micro_outside le_rfl hp hb x hi)
    (fun _ hi => hy.micro_outside hj hp hb x hi) i
  intro k hk
  rw [microGap,microGap,two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add
    (hy.micro_inside hn hr hj hp hb x hk) (hy.micro_inside hn hr hj hp hb (changed a x) hk))

include hy hr hj hp hc in
theorem coarse_change (x : Site → P.menu.A) (i : Site) :
    ((box j).card:ℝ) *
      |(if i ∈ box j then D.coarseGap j x (W.radial w a) h i else 0) -
       (if i ∈ box (8*r) then D.coarseGap (8*r) x (W.radial w a) h i else 0)| ≤
        B * bill P w n r j := by
  apply volume_change (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _
    (Nat.cast_nonneg _)
  refine padded_change (mul_nonneg hp.le (expense_nonneg _ _ _ _))
    (mul_nonneg hp.le (expense_nonneg _ _ _ _))
    (box_sub hj) (Zone.inner_subset hr le_rfl) _ _ ?_
    (fun _ hi => hy.coarse_outside le_rfl hp hc x hi)
    (fun _ hi => hy.coarse_outside hj hp hc x hi) i
  intro k hk
  rw [coarseGap,coarseGap,two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add
    (hy.coarse_inside hr hj hp hc x hk) (hy.coarse_inside hr hj hp hc (changed a x) hk))

end Realized
end UniqueCFT.Report.Radial.Step
end
