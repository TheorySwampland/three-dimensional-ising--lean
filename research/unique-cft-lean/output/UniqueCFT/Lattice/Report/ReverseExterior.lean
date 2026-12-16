module

public import UniqueCFT.Lattice.Report.ReverseFixed
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A fixed infinite fine exterior has only exponentially small effect
on local reverse readings when the whole intervening coarse region is
reported. The bound is independent of all assigned letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed

open QFTModel.Ising3D MeasureTheory Filter Mixing Response.Block
open Instrument (blockLaw region likelihood likelihood_integral_pos likelihood_positive)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j k : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n} {t : ℝ}

theorem spin_fixed (W : Allowed P s) (V : Allowed P (s*n)) (hn : 0 < n)
    (x y : Site → P.menu.A) {E : Finset Site} (he : Disjoint E (box (n*(j+2))))
    {f : SpinConfiguration → ℝ} (hf : SpinLocal ((box k).biUnion (Seam.cell (s*n))) f)
    (hg : ∀ σ, |f σ| ≤ 1) :
    |weightedMean ν (fun σ => likelihood W.copies E y σ * likelihood V.copies (box j) x σ) f -
      weightedMean ν (likelihood V.copies (box j) x) f| ≤ Reach.budget k (box j) (box j) := by
  let K (i : Site) (σ : SpinConfiguration) := ((V.copies i).kernel σ).mass (x i)
  let X := likelihood W.copies E y
  let L := likelihood V.copies (box j) x
  have hr : Reach.Ready ν ((s*n:ℕ):ℝ)⁻¹ P.r (s*n) k (Reach.rate/196) (box j) (box j) K :=
    Reach.Ready.initial (fun i _ => V.admissible.locality i (x i))
      (fun i _ σ => (((V.copies i).kernel σ).positive _).le)
      (fun i _ _ => V.admissible i (x i))
  have hp (σ) : 0 < X σ * L σ :=
    mul_pos (likelihood_positive _ _ _ _) (likelihood_positive _ _ _ _)
  have hx : 0 < ∫ σ, X σ * L σ ∂ν.val.toMeasure := by
    have hu : Function.support (fun σ => X σ * L σ) = Set.univ :=
      Set.eq_univ_of_forall fun σ => (hp σ).ne'
    have hL := (W.admissible.likelihood E y).product (V.admissible.likelihood (box j) x)
    rw [integral_pos_iff_support_of_nonneg (fun σ => (hp σ).le) (hL.integrable ν.val),
      hu, measure_univ]
    exact zero_lt_one
  have h₁ : (fun σ => (1:ℝ) * factors (box j) K σ) = L := funext fun _ => one_mul _
  have hy : 0 < ∫ σ, (1:ℝ) * factors (box j) K σ ∂ν.val.toMeasure := by
    rw [h₁]
    exact likelihood_integral_pos _ _ _ _
  have := V.pos
  have H := Reach.explore (by positivity) (inv_mul_cancel₀ (by positivity)) P.positive
    (P.width.trans (P.buffer.trans P.inside)) (by have := Reach.rate_pos; positivity)
    V.applies.2.1 hr (buffer_disjoint W.pos hn he)
    (W.admissible.likelihood E y) (show SpinLocal (E.biUnion (Seam.cell s))
      (fun _ => (1:ℝ)) from fun _ _ _ => rfl)
    (fun _ => (likelihood_positive _ _ _ _).le) (fun _ => zero_le_one) hx hy hf hg
  rw [h₁] at H
  exact H

namespace Follows

variable (h : W.Follows V hn t) (a : P.menu.A) {S : Finset Site}
    {f : (Site → P.menu.A) → ℝ}

include h in
theorem exterior (hkj : k ≤ j) (hc : ∀ i ∈ S, owner n i ∈ box k)
    (hf : Reads S f) (hg : ∀ z, |f z| ≤ 1) (x y : Site → P.menu.A)
    (anchor : ↥(box (n*(j+2))) → P.menu.A) :
    let J := box (n*(j+2))
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    |((region W.conditional J y anchor).observed (T.compile J a).law (box j) x).mean
        (fun z => f (Update.fill J a z)) - W.back hn t V.slot a (box j) x f| ≤
      Reach.budget (k+1) (box j) (box j) := by
  intro J T
  let E := Outside.cube J
  have h₁ := W.limit.observed E y anchor (T.compile J a).law (box j) x
    (fun z => f (Update.fill J a z))
  have ht : T.Realizes W.copies V.copies := h
  have hb : box k ⊆ box j := fun _ hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans hkj)
  have hJ : T.inputs (box j) ⊆ J := Update.cell_inputs_subset _ hn t _ j
  have hS : S ⊆ T.inputs (box k) :=
    fun i hi => ((P.menu.rule V.slot).mem_inputs hn t P.menu.mark i (box k)).mpr (hc i hi)
  have he : T.posteriorAt W.copies a J (box k) x f =
      T.posteriorAt W.copies a (T.inputs (box k)) (box k) x f :=
    funext (T.project W.copies a ((T.inputs_mono hb).trans hJ) hS (Finset.Subset.refl _) hf x)
  apply le_of_tendsto ((h₁.sub tendsto_const_nhds).abs)
  refine .of_forall fun i => ?_
  rw [ht.fixed_reverse ν a hb hJ hc hf x (E.cells i) y, he, h.reverse a hb hc hf x]
  exact W.spin_fixed V hn x y (E.avoids i)
    ((P.menu.rule V.slot).local_posterior hn t P.menu.mark W.pos W.copies W.copies_sites a k x f)
    (T.posteriorAt_bound W.copies a _ _ _ hg)

end Follows
end UniqueCFT.Report.Allowed
end
