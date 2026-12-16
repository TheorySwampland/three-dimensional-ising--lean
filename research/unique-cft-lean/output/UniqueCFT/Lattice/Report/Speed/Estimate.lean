module

public import UniqueCFT.Lattice.Report.Speed.Derivative
public import UniqueCFT.Lattice.Report.Speed.Zone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each translated insertion is controlled by one of two comparisons.
For inner insertions change the radius. For outer insertions replace
the central reported symbol while keeping the radius fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s j r : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {W : Allowed P s} {Y : Allowed P (s*n)}
    {x : Site → P.menu.A} {i : Site} {h : Space P.menu.A} {B : ℝ}

def innerPrice (r j : ℕ) :=
  Reach.budget (2*r+6) (box j) (box j) + 3 * Reach.budget (2*r+6) (box (8*r)) (box (8*r))

def outerPrice (P : Protocol ν p) (r : ℕ) :=
  3 * Reach.budget 1 (box r) (box r) / P.menu.floor^2

def expense (P : Protocol ν p) (w : Weight) (r j : ℕ) :=
  2 * w.value⁻¹ ^ (16*r) + innerPrice r j + outerPrice P r

theorem innerPrice_nonneg (r j : ℕ) : 0 ≤ innerPrice r j :=
  add_nonneg (Reach.budget_nonneg _ _ _) (mul_nonneg (by norm_num)
    (Reach.budget_nonneg _ _ _))

theorem outerPrice_nonneg (P : Protocol ν p) (r : ℕ) : 0 ≤ outerPrice P r :=
  div_nonneg (mul_nonneg (by norm_num) (Reach.budget_nonneg _ _ _)) (sq_nonneg _)

theorem expense_nonneg (P : Protocol ν p) (w : Weight) (r j : ℕ) : 0 ≤ expense P w r j :=
  add_nonneg (add_nonneg (by have := w.pos; positivity) (innerPrice_nonneg _ _))
    (outerPrice_nonneg _ _)

theorem truncation_bound (hb : 4*(w.cost * ‖h‖) ≤ B) (i : Site) (z : Site → P.menu.A) :
    |source w a h i z - localized w a h i (16*r) z| ≤ B * w.value⁻¹ ^ (16*r) := by
  have hc : 0 ≤ w.cost * ‖h‖ := mul_nonneg w.cost_pos.le (norm_nonneg _)
  have ht := source_truncation w a h z i (16*r)
  linarith only [ht,mul_le_mul_of_nonneg_right (show 2*(w.cost * ‖h‖) ≤ B by
    linarith only [hc,hb]) (pow_nonneg (inv_nonneg.mpr w.pos.le) (16*r))]

namespace Realized

variable (hy : D.Realized W Y) (hn : 32 ≤ n) (hr : 1 ≤ r) (hj : 8*r ≤ j)
    (hp : 0 < B) (hb : 4*(w.cost * ‖h‖) ≤ B)

include hy hn hr hj hp hb in
theorem micro_inside (x : Site → P.menu.A) (hi : i ∈ Zone.near n r) :
    dist (D.micro j x (W.radial w a) h i) (D.micro (8*r) x (W.radial w a) h i) ≤
      B * expense P w r j := by
  let f := localized w a h i (16*r)
  have hl : Reads (around i (16*r)) f := localized_reads w a h i _
  have hf (z : Site → P.menu.A) : |f z| ≤ B := (localized_bound w a h z i _).trans hb
  have hu : dist (D.expect j x (W.radial w a) f) (D.expect (8*r) x (W.radial w a) f) ≤
      B * innerPrice r j :=
    hy.inside (Zone.inner_radius hr) hj (fun _ hz => Zone.near_owner hn hi hz) hl hp hf
  have hg (m : ℕ) := D.expect_gap m x (W.radial w a)
    (f := source w a h i) (g := f) (truncation_bound (r := r) hb i)
  rw [micro,micro]
  apply (dist_triangle4 _ _ _ _).trans
  refine (add_le_add (add_le_add (hg j) hu) ((dist_comm _ _).trans_le (hg (8*r)))).trans ?_
  unfold expense
  linarith only [mul_nonneg hp.le (outerPrice_nonneg P r)]

include hy hj hp hb in
theorem micro_outside (x : Site → P.menu.A) (hi : i ∉ Zone.near n r) :
    |D.microGap j x (W.radial w a) h i| ≤ B * expense P w r j := by
  let f := localized w a h i (16*r)
  have hl : Reads (around i (16*r)) f := localized_reads w a h i _
  have hf (z : Site → P.menu.A) : |f z| ≤ B := (localized_bound w a h z i _).trans hb
  have hu : dist (D.expect j x (W.radial w a) f) (D.expect j (changed a x) (W.radial w a) f) ≤
      B * outerPrice P r :=
    hy.outside (by omega : r ≤ j) (changed_off x) hl (fun _ hz => Zone.far hi hz) hp hf
  have hg (y) := D.expect_gap j y (W.radial w a)
    (f := source w a h i) (g := f) (truncation_bound (r := r) hb i)
  rw [microGap,← Real.dist_eq,micro,micro]
  refine ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add (hg x) hu) ((dist_comm _ _).trans_le (hg (changed a x))))).trans ?_
  unfold expense
  linarith only [mul_nonneg hp.le (innerPrice_nonneg r j)]

variable (hc : ∀ x k z, |D.response x (W.radial w a) h k z| ≤ B)

include hy hr hj hp hc in
theorem coarse_inside (x : Site → P.menu.A) (hi : i ∈ Zone.inner r) :
    dist (D.coarse j x (W.radial w a) h i) (D.coarse (8*r) x (W.radial w a) h i) ≤
      B * expense P w r j := by
  have hu : dist (D.coarse j x (W.radial w a) h i) (D.coarse (8*r) x (W.radial w a) h i) ≤
      B * innerPrice r j :=
    hy.inside (Zone.inner_radius hr) hj (fun _ hz => Zone.inner_owner D.positive hi hz)
      (D.response_reads x _ h i) hp (hc x i)
  exact hu.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
    (by have := w.pos; positivity : 0 ≤ 2 * w.value⁻¹ ^ (16*r))).trans
      (le_add_of_nonneg_right (outerPrice_nonneg _ _))) hp.le)

include hy hj hp hc in
theorem coarse_outside (x : Site → P.menu.A) (hi : i ∉ Zone.inner r) :
    |D.coarseGap j x (W.radial w a) h i| ≤ B * expense P w r j := by
  have hne : i ≠ 0 := fun he => hi (he.symm ▸ zero_box _)
  have he : D.response (changed a x) (W.radial w a) h i = D.response x (W.radial w a) h i := by
    funext z
    rw [response,response,changed_off x i hne]
  rw [coarseGap,← Real.dist_eq,coarse,coarse,he]
  have ho := hy.outside (by omega : r ≤ j) (changed_off (a := a) x) (D.response_reads x _ h i)
    (fun _ hz => Zone.outer D.positive hi hz) hp (hc x i)
  exact ho.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg
    (by have := w.pos; positivity) (innerPrice_nonneg _ _))) hp.le)

end Realized
end UniqueCFT.Report.Radial.Step
end
