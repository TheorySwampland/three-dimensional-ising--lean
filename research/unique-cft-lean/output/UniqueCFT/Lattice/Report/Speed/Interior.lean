module

public import UniqueCFT.Lattice.Report.Speed.Flip
public import UniqueCFT.Lattice.Report.ReverseExterior

/-! The actual single-site ratio can be computed with an arbitrary
fixed exterior of fine letters. The complete coarse record between
the target and this exterior gives an exponential error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Real Response.Block
open Instrument (region)
open scoped Classical Topology

namespace Protocol

variable {ν : CriticalState} {p : NormalizationTest} (P : Protocol ν p)

def price (j : ℕ) : ℝ :=
  Reach.budget 1 (box j) (box j) / (P.menu.floor * P.menu.floor) +
    2 * (P.tail j / (P.menu.floor / 2))

theorem price_nonneg (j : ℕ) : 0 ≤ P.price j :=
  add_nonneg (div_nonneg (Reach.budget_nonneg _ _ _) (mul_pos P.menu.pos P.menu.pos).le)
    (mul_nonneg (by norm_num) (div_nonneg (P.tail_nonneg j) (half_pos P.menu.pos).le))

theorem price_geometric :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, P.price j ≤ B * (3/4:ℝ)^j := by
  let m := P.menu.floor / 2
  let C := 216 * (2:ℝ)^7 / (P.menu.floor * P.menu.floor) +
    2 * ((1 + Fintype.card P.menu.A : ℝ) * (216 * (2:ℝ)^6 / m) / m)
  have hm : 0 < m := half_pos P.menu.pos
  have hf := P.menu.pos
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [Reach.eventually_geometric 1, P.tail_geometric] with j hj h
  refine (add_le_add (div_le_div_of_nonneg_right hj (mul_pos hf hf).le)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hm.le)
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  unfold C m
  ring

end Protocol

namespace Formula

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ} (F : Formula φ r m)
    {n : ℕ} (hn : 0 < n) (t : ℝ) (H : A → ℝ) (j : ℕ)
    (a : A) (q : Law (↥(box (n*(j+2))) → A)) (y : Site → A)

def logTrial : ℝ :=
  log (q.mean (((F.update hn t H).compile (box (n*(j+2))) a).probability (box j) y))

def trial (c : A) : ℝ := F.logTrial hn t H j a q (Function.update y 0 (y 0)) -
  F.logTrial hn t H j a q (Function.update y 0 c)

end Formula

namespace Allowed.Follows

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {Y : Allowed P (s*n)} {u : ℝ} {hn : 0 < n}

set_option maxHeartbeats 650000 in
theorem trial_dist (h : W.Follows Y hn u) (j : ℕ) (a c : P.menu.A)
    (x e : Site → P.menu.A) (anchor : ↥(box (n*(j+2))) → P.menu.A) :
    dist ((P.menu.rule Y.slot).trial hn u P.menu.mark j a
      (region W.conditional _ e anchor) x c) (Y.q c x) ≤ P.price j := by
  let F := P.menu.rule Y.slot
  let T := F.update hn u P.menu.mark
  let J := box (n*(j+2))
  let L := region W.conditional J e anchor
  let v := Function.update x 0 c
  let m := P.menu.floor
  let f := T.flipWeight m c (x 0)
  let A := (L.observed (T.compile J a).law (box j) v).mean (fun z => f (Update.fill J a z))
  let B := W.back hn u Y.slot a (box j) v f
  have hm : 0 < m := P.menu.pos
  have hf (z : Site → P.menu.A) : m*m ≤ f z ∧ |f z| ≤ 1 :=
    T.flip_bound _ _ hm (fun _ b => F.block_lower n u P.menu.mark _ b) z
  have hA : m*m ≤ A := Law.le_mean _ (fun _ => (hf _).1)
  have hB : m*m ≤ B := Law.le_mean _ (fun _ => (hf _).1)
  have hD : |A-B| ≤ Reach.budget 1 (box j) (box j) := by
    have hs : ∀ i ∈ T.active 0, owner n i ∈ box 0 :=
      fun i hi => (T.owner 0 i hi).symm ▸ zero_box 0
    exact h.exterior a (Nat.zero_le j) hs (T.reads_flip m c (x 0))
      (fun z => (hf z).2) v e anchor
  have hp := mul_pos hm hm
  have hd : dist (log A) (log B) ≤ Reach.budget 1 (box j) (box j) / (m*m) := by
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨log_gap_of_floor (hp.trans_le hA) hp hB hD,
      log_gap_of_floor (hp.trans_le hB) hp hA ((abs_sub_comm _ _).trans_le hD)⟩
  have he : log A = log m + F.trial hn u P.menu.mark j a L x c :=
    T.log_flip c (x 0) hm a (zero_box j) x L
  have he' : log B = log m + Y.finiteQ j c x := h.back_flip j a c x
  rw [he,he',dist_add_left] at hd
  exact (dist_triangle _ (Y.finiteQ j c x) _).trans (add_le_add hd (Y.finiteQ_error j c x))

end Allowed.Follows
end UniqueCFT.Report
end
