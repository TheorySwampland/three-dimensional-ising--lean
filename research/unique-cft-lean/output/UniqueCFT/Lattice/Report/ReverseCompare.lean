module

public import UniqueCFT.Lattice.Report.ReverseFactor

/-! Uniform comparison of local spin readings under two distant
fine-letter weights. Both weights may be supported all the way to the
finite-region boundary and the external record is arbitrary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed

open QFTModel.Ising3D MeasureTheory Filter Mixing Response.Block
open Instrument (likelihood likelihood_positive)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n m k : ℕ} {W : Allowed P s} {V : Allowed P (s*n)}
    {hn : 0 < n} {t : ℝ} {O J E : Finset Site}
    {f g : (↥J → P.menu.A) → ℝ}

theorem cost_positive (W : Allowed P s) (hn : 0 < n) (t : ℝ) (i : P.menu.I)
    (a : P.menu.A) (x y : Site → P.menu.A) (E O : Finset Site) (hf : ∀ z, 0 < f z) :
    0 < ∫ σ, likelihood W.copies E y σ * W.cost hn t i a O x f σ ∂ν.val.toMeasure := by
  let F (σ : SpinConfiguration) := likelihood W.copies E y σ * W.cost hn t i a O x f σ
  have hp (σ) : 0 < F σ := mul_pos (likelihood_positive _ _ _ _) (W.cost_pos hn t i a O x hf σ)
  have hu : Function.support F = Set.univ := Set.eq_univ_of_forall fun σ => (hp σ).ne'
  have hl : SpinLocal ((E.biUnion (Seam.cell s)) ∪ (W.array J).sites) F :=
    (W.admissible.likelihood E y).product ((W.array J).mean_local _)
  change 0 < ∫ σ, F σ ∂ν.val.toMeasure
  rw [integral_pos_iff_support_of_nonneg (fun σ => (hp σ).le) (hl.integrable ν.val),
    hu, measure_univ]
  exact zero_lt_one

namespace Follows

theorem compare_cost (h : W.Follows V hn t) (a : P.menu.A) (x y : Site → P.menu.A)
    (ho : ((P.menu.rule V.slot).update hn t P.menu.mark).inputs O ⊆ J)
    (he : Disjoint E (box (n*(m+2)))) (hbox : box m ⊆ O)
    (hf : Reads (farSide J n m) f) (hg : Reads (farSide J n m) g)
    (pf : ∀ z, 0 < f z) (pg : ∀ z, 0 < g z) {u : SpinConfiguration → ℝ}
    (hu : SpinLocal ((box k).biUnion (Seam.cell (s*n))) u) (hb : ∀ σ, |u σ| ≤ 1) :
    |weightedMean ν (fun σ => likelihood W.copies E y σ * W.cost hn t V.slot a O x f σ) u -
      weightedMean ν (fun σ => likelihood W.copies E y σ * W.cost hn t V.slot a O x g σ) u| ≤
      Reach.budget k (box m) (box m) := by
  let K (i : Site) (σ : SpinConfiguration) := ((V.copies i).kernel σ).mass (x i)
  let D := (O ∩ box (m+1)) \ box m
  let X (b : (↥J → P.menu.A) → ℝ) (σ : SpinConfiguration) :=
    likelihood W.copies E y σ * (W.cost hn t V.slot a (O \ box (m+1)) x b σ *
      likelihood V.copies D x σ)
  let C := E.biUnion (Seam.cell s) ∪
    ((farSide J n m).biUnion (fun j => (W.copies j.val).sites) ∪ D.biUnion (Seam.cell (s*n)))
  have hx (b) (hb' : Reads (farSide J n m) b) : SpinLocal C (X b) :=
    (W.admissible.likelihood E y).product
      ((W.cost_local hn t V.slot a O x hb').product (V.admissible.likelihood D x))
  have hc (z) (hz : z ∈ C) : z ∉ (box m).biUnion (Seam.cell (s*n)) := by
    rcases Finset.mem_union.mp hz with hz|hz
    · exact buffer_disjoint W.pos hn he z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨i,hi,hiz⟩ := Finset.mem_biUnion.mp hz
      exact far_away W.pos hn hi (W.copies_sites i.val hiz)
    · exact Instrument.outside_union (O ∩ box (m+1)) ∅ (box m) (s*n) z
        (Finset.mem_union_left _ hz)
  have hp (b) (pb : ∀ z, 0 < b z) (σ) : 0 ≤ X b σ :=
    (mul_pos (likelihood_positive _ _ _ _)
      (mul_pos (W.cost_pos (f := b) hn t V.slot a _ x pb σ) (likelihood_positive _ _ _ _))).le
  have hw (b) (hb' : Reads (farSide J n m) b) :
      (fun σ => X b σ * factors (box m) K σ) =
        fun σ => likelihood W.copies E y σ * W.cost hn t V.slot a O x b σ := by
    funext σ
    rw [h.outer_cost a x ho hbox hb' σ]
    exact mul_assoc _ _ _
  have hi (b) (hb' : Reads (farSide J n m) b) (pb : ∀ z, 0 < b z) :
      0 < ∫ σ, X b σ * factors (box m) K σ ∂ν.val.toMeasure := by
    rw [hw b hb']
    exact W.cost_positive (f := b) hn t V.slot a x y E O pb
  have hr : Reach.Ready ν ((s*n:ℕ):ℝ)⁻¹ P.r (s*n) k (Reach.rate/196) (box m) (box m) K :=
    Reach.Ready.initial (fun i _ => V.admissible.locality i (x i))
      (fun i _ σ => (((V.copies i).kernel σ).positive _).le)
      (fun i _ _ => V.admissible i (x i))
  have := V.pos
  rw [← hw f hf, ← hw g hg]
  exact Reach.explore (by positivity) (inv_mul_cancel₀ (by positivity)) P.positive
    (P.width.trans (P.buffer.trans P.inside)) (by have := Reach.rate_pos; positivity)
    V.applies.2.1 hr hc (hx _ hf) (hx _ hg) (hp _ pf) (hp _ pg) (hi _ hf pf) (hi _ hg pg) hu hb

end Follows
end UniqueCFT.Report.Allowed
end
