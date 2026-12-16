module

public import UniqueCFT.Lattice.Report.ReverseOdds
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Uniform screening of an arbitrary distant fine-letter test against
a change of the central reported symbol. All fine exterior labels and
all common coarse outcomes are fixed throughout the comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed.Follows

open QFTModel.Ising3D Response.Block
open Instrument (region)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius_eq_zero)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m j : ℕ} {W : Allowed P s} {V : Allowed P (s*n)}
    {hn : 0 < n} {t : ℝ} {O J : Finset Site}

set_option maxHeartbeats 500000 in
theorem region_flip (h : W.Follows V hn t) (a : P.menu.A) (x x' y : Site → P.menu.A)
    (anchor : ↥J → P.menu.A)
    (ho : ((P.menu.rule V.slot).update hn t P.menu.mark).inputs O ⊆ J)
    (hj : box (n*(m+2)) ⊆ J) (hbox : box m ⊆ O)
    (hxx : ∀ i ∈ O, i ≠ 0 → x i = x' i)
    {f : (↥J → P.menu.A) → ℝ} (hf : Reads (remote J n m) f) (bf : ∀ z, |f z| ≤ 1) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let q := region W.conditional J y anchor
    |(q.observed (T.compile J a).law O x).mean f -
      (q.observed (T.compile J a).law O x').mean f| ≤
      3 * Reach.budget 1 (box m) (box m) / P.menu.floor^2 := by
  intro T q
  let L := q.observed (T.compile J a).law O x
  let g := fun z => P.menu.floor * ((T.rule 0 z).mass (x' 0) / (T.rule 0 z).mass (x 0))
  have hh (z) : P.menu.floor^2 ≤ g z ∧ |g z| ≤ 1 :=
    (T.rule 0 z).odds_bounds _ _ P.menu.pos
      ((P.menu.rule V.slot).block_lower n t _ _ _) ((P.menu.rule V.slot).block_lower n t _ _ _)
  have hg : Reads (Seam.cell n 0) g := by
    intro z u hzu
    unfold g
    rw [T.local_rule 0 z u hzu]
  have hz : (0:Site) ∈ box 0 := mem_box_iff_latticeRadius_le.mpr
    (latticeRadius_eq_zero.mpr rfl).le
  have h₀ : (0:Site) ∈ O := hbox (mem_box_iff_latticeRadius_le.mpr
    ((latticeRadius_eq_zero.mpr rfl).le.trans (Nat.zero_le _)))
  have hc : ∀ i ∈ Seam.cell n 0, owner n i ∈ box 0 :=
    fun _ hi => (owner_eq hn hi).symm ▸ hz
  have he := h.region_covariance a x y anchor ho hj (Nat.zero_le _) hbox
    hf bf hc hg (fun z => (hh z).2)
  have hl : P.menu.floor^2 ≤ L.mean (fun z => g (Update.fill J a z)) :=
    L.le_mean fun _ => (hh _).1
  have hp := pow_pos P.menu.pos 2
  have hu : 0 < L.mean (fun z => g (Update.fill J a z)) := hp.trans_le hl
  rw [abs_sub_comm, le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hu, ← abs_mul]
  exact (congrArg abs (q.observed_difference (T.compile J a).law O h₀ hxx P.menu.pos f)).trans_le he

theorem exterior_flip (h : W.Follows V hn t) (a : P.menu.A) (x x' y : Site → P.menu.A)
    (anchor : ↥(box (n*(j+2))) → P.menu.A) (hm : m ≤ j)
    (hxx : ∀ i ∈ box j, i ≠ 0 → x i = x' i)
    {f : (↥(box (n*(j+2))) → P.menu.A) → ℝ}
    (hf : Reads (remote (box (n*(j+2))) n m) f) (bf : ∀ z, |f z| ≤ 1) :
    let J := box (n*(j+2))
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let q := region W.conditional J y anchor
    |(q.observed (T.compile J a).law (box j) x).mean f -
      (q.observed (T.compile J a).law (box j) x').mean f| ≤
      3 * Reach.budget 1 (box m) (box m) / P.menu.floor^2 :=
  h.region_flip a x x' y anchor (Update.cell_inputs_subset _ hn t _ j)
    (fun _ hi => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm 2))))
    (fun _ hi => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans hm))
    hxx hf bf

end UniqueCFT.Report.Allowed.Follows
end
