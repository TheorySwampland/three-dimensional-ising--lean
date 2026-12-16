module

public import UniqueCFT.Lattice.Report.Speed.Log
public import UniqueCFT.Lattice.Report.Speed.Root
import Mathlib.Tactic.Linarith

/-! Stability of finite-volume probabilities under a change of the
physical rooted specification. Reanchoring at a crossing atom gives
a bound linear in the number of cells, with no alphabet dependence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real
open Instrument (entry overwrite region)
open scoped Classical

namespace Brook

variable {I A : Type} [DecidableEq I] {p q : Entry I A → ℝ} {d : ℝ}

theorem Positive.ratio_self (hp : Positive p) (x : I → A) (l : List I) :
    ratio p x x l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [ratio,div_self (hp _).ne',Function.update_eq_self,ih,one_mul]

theorem log_ratio_dist (hp : Positive p) (hq : Positive q)
    (h : ∀ i x b c, dist (log (p (i,x,b) / p (i,x,c))) (log (q (i,x,b) / q (i,x,c))) ≤ d)
    (x y : I → A) (l : List I) :
    dist (log (ratio p x y l)) (log (ratio q x y l)) ≤ l.length * d := by
  induction l generalizing y with
  | nil => simp [ratio]
  | cons i l ih =>
    rw [ratio,ratio,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact Speed.log_dist_mul (div_pos (hp _) (hp _)) (div_pos (hq _) (hq _))
      (hp.ratio_pos _ _ _) (hq.ratio_pos _ _ _) (h _ _ _ _) (ih _)

variable [Fintype I] [Fintype A]

theorem Positive.log_ratio_mass (hp : Positive p) (x y : I → A) :
    log ((law p hp y).mass x) - log ((law p hp y).mass y) = log (weight p y x) := by
  change log (weight p y x / _) - log (weight p y y / _) = _
  have h1 : 0 < weight p y x := hp.ratio_pos x y _
  have h2 : 0 < weight p y y := hp.ratio_pos y y _
  have he : weight p y y = 1 := hp.ratio_self y _
  rw [log_div h1.ne' (hp.total_pos y).ne',log_div h2.ne' (hp.total_pos y).ne',
    sub_sub_sub_cancel_right,he, log_one, sub_zero]

end Brook

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t : ℕ} {W : Allowed P s} {U : Allowed P t} {a : P.menu.A} {δ : ℝ}

theorem log_ratio_dist (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ)
    (i : Site) (x : Site → P.menu.A) (b c : P.menu.A) :
    dist (log ((W.conditional i x).mass b / (W.conditional i x).mass c))
      (log ((U.conditional i x).mass b / (U.conditional i x).mass c)) ≤ 2*δ := by
  have hb := h (evaluation i x b)
  have hc := h (evaluation i x c)
  simp only [q_evaluation, Law.logRatio_sub] at hb hc
  have ht := (dist_sub_sub_le _ _ _ _).trans (add_le_add hb hc)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,← two_mul] at ht
  rw [log_div (Law.positive _ _).ne' (Law.positive _ _).ne',
    log_div (Law.positive _ _).ne' (Law.positive _ _).ne']
  exact ht

theorem log_region_ratio (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ)
    (S : Finset Site) (e : Site → P.menu.A) (anchor x y : ↥S → P.menu.A) :
    dist ((region W.conditional S e anchor).logRatio y x)
      ((region U.conditional S e anchor).logRatio y x) ≤ S.card * (2*δ) := by
  have hw := Instrument.entry_positive W.conditional S e
  have hu := Instrument.entry_positive U.conditional S e
  rw [W.limit.independent (Outside.cube S) e anchor y,
    U.limit.independent (Outside.cube S) e anchor y,Law.logRatio_sub,Law.logRatio_sub,
    region,region,hw.log_ratio_mass,hu.log_ratio_mass]
  simpa only [Brook.weight,Finset.length_toList,Finset.card_univ,Fintype.card_coe] using
    Brook.log_ratio_dist hw hu
      (fun i z b c => log_ratio_dist h i.val (overwrite S e z) b c) x y Finset.univ.toList

private theorem log_region_sub (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ)
    (S : Finset Site) (e : Site → P.menu.A) (anchor x : ↥S → P.menu.A) :
    log ((region W.conditional S e anchor).mass x) -
      log ((region U.conditional S e anchor).mass x) ≤ S.card * (2*δ) := by
  let w := region W.conditional S e anchor
  let u := region U.conditional S e anchor
  have hy : ∃ y, w.mass y ≤ u.mass y := by
    by_contra! hlt
    have hs := Finset.sum_lt_sum_of_nonempty ⟨x,Finset.mem_univ x⟩ (fun y _ => hlt y)
    rw [w.total,u.total] at hs
    exact lt_irrefl _ hs
  obtain ⟨y,hy⟩ := hy
  have hl : dist (w.logRatio y x) (u.logRatio y x) ≤ S.card * (2*δ) :=
    log_region_ratio h S e anchor x y
  rw [Real.dist_eq,Law.logRatio_sub,Law.logRatio_sub] at hl
  change log (w.mass x) - log (u.mass x) ≤ _
  linarith only [(abs_le.mp hl).2,log_le_log (w.positive y) hy]

theorem log_region_dist (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ)
    (S : Finset Site) (e : Site → P.menu.A) (anchor x : ↥S → P.menu.A) :
    dist (log ((region W.conditional S e anchor).mass x))
      (log ((region U.conditional S e anchor).mass x)) ≤ S.card * (2*δ) := by
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨log_region_sub h S e anchor x,
    log_region_sub (W := U) (U := W) (a := a) (fun t => (dist_comm _ _).trans_le (h t))
      S e anchor x⟩

end Allowed
end UniqueCFT.Report
end
