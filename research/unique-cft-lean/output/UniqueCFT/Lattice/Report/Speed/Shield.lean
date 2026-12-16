module

public import UniqueCFT.Lattice.Report.Speed.Brook
public import UniqueCFT.Lattice.Report.BlockApproximation
import Mathlib.Tactic.Linarith

/-! Comparing central letters under two physical rules through the
same finite buffer. The error bound applies to the logarithm of the
probability of any atom, including rare observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real
open Response.Block (Table entries)
open Instrument (entry region restrictReading)
open scoped Classical

namespace Speed

theorem log_approx {u v ε : ℝ} (he : ε ≤ 1/2) (hv : 0 < v)
    (h : u ∈ Set.Icc ((1-ε)*v) ((1+ε)*v)) :
    0 < u ∧ dist (log u) (log v) ≤ 2*ε := by
  have hu : v / 2 ≤ u := by linarith only [mul_le_mul_of_nonneg_right he hv.le,h.1]
  have hp := (half_pos hv).trans_le hu
  have hd : |u-v| ≤ ε*v := abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  refine ⟨hp,?_⟩
  rw [Real.dist_eq,abs_sub_le_iff,show 2*ε = ε*v/(v/2) from
    (eq_div_iff (half_pos hv).ne').mpr (by ring)]
  exact ⟨log_gap_of_floor hp (half_pos hv) (half_le_self hv.le) hd,
    log_gap_of_floor hv (half_pos hv) hu ((abs_sub_comm _ _).trans_le hd)⟩

end Speed

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t d m l : ℕ} {W : Allowed P s} {U : Allowed P t} {a : P.menu.A} {δ ε : ℝ}

theorem log_table_dist (hs : Shield ν d ε) (he : ε ≤ 1/2) (hl : 0 < l) (hm : m ≤ l)
    (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ) (x : Table m P.menu.A) :
    dist (log (((entries W.copies m).law ν.val).mass x))
      (log (((entries U.copies m).law ν.val).mass x)) ≤
      2*ε + (buffer d l).card * (2*δ) + 2*ε := by
  let S := buffer d l
  let f := fun y : Table m P.menu.A => if y = x then (1:ℝ) else 0
  have hf (y) : 0 ≤ f y := by unfold f; split <;> norm_num
  let g := restrictReading (buffer_subset d hm) f
  let e := fun _ : Site => a
  let b := fun _ : ↥S => a
  have ha {u : ℕ} (V : Allowed P u) :
      0 < (region V.conditional S e b).mean g ∧
      dist (log ((region V.conditional S e b).mean g))
        (log (((entries V.copies m).law ν.val).mass x)) ≤ 2*ε := by
    have hp := V.central_comparison hs hl hm f hf e b
    have heq : ((entries V.copies m).law ν.val).mean f =
        ((entries V.copies m).law ν.val).mass x := by simp [Law.mean,f]
    rw [heq] at hp
    exact Speed.log_approx he (Law.positive _ _) hp
  have hd := Speed.log_dist_mean (p := region W.conditional S e b)
    (q := region U.conditional S e b) (log_region_dist h S e b)
    (f := g) (fun _ => hf _) (ha W).1 (ha U).1
  exact (dist_triangle4 _ (log ((region W.conditional S e b).mean g))
    (log ((region U.conditional S e b).mean g)) _).trans
      (add_le_add (add_le_add ((dist_comm _ _).trans_le (ha W).2) hd) (ha U).2)

theorem same_law_of_q_eq (h : W.q a = U.q a) (m : ℕ) :
    (entries W.copies m).law ν.val = (entries U.copies m).law ν.val := by
  ext x
  apply log_injOn_pos (Law.positive _ _) (Law.positive _ _)
  apply dist_le_zero.mp
  by_contra! hpos
  let b := dist (log (((entries W.copies m).law ν.val).mass x))
    (log (((entries U.copies m).law ν.val).mass x))
  let ε := min (1/2) (b/8)
  have hp : 0 < ε := lt_min (by norm_num) (div_pos hpos (by norm_num))
  obtain ⟨d,_,hd⟩ := exists_shield ν hp
  have ht := log_table_dist hd (min_le_left _ _) (Nat.succ_pos m) (Nat.le_succ m)
    (W := W) (U := U) (a := a) (δ := 0) (fun y => by rw [h,dist_self]) x
  change b ≤ _ at ht
  change 0 < b at hpos
  have he : ε ≤ b/8 := min_le_right _ _
  linarith only [ht,hpos,he]

end Allowed
end UniqueCFT.Report
end
