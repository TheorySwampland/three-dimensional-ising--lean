module

public import UniqueCFT.Lattice.Report.Polymer.Aligned

/-! The last coarse layers and the prescribed exterior fine letters
enter together as one outside weight. Only the core contributes to
the screening budget. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed

open QFTModel.Ising3D MeasureTheory Filter Mixing Response.Block
open Instrument (region likelihood likelihood_integral_pos likelihood_positive)
open Radial.Step (alignedInput aligned_inputs box_sub)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j m k : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n} {t : ℝ}

theorem spin_aligned (W : Allowed P s) (V : Allowed P (s*n)) (hn : 0 < n)
    (x e : Site → P.menu.A) (hb : box m ⊆ box j)
    {E : Finset Site} (he : Disjoint E (box (n*(m+2))))
    {f : SpinConfiguration → ℝ} (hf : SpinLocal ((box k).biUnion (Seam.cell (s*n))) f)
    (hg : ∀ σ, |f σ| ≤ 1) :
    |weightedMean ν (fun σ => likelihood W.copies E e σ * likelihood V.copies (box j) x σ) f -
      weightedMean ν (likelihood V.copies (box m) x) f| ≤ Reach.budget k (box m) (box m) := by
  let K (i : Site) (σ : SpinConfiguration) := ((V.copies i).kernel σ).mass (x i)
  let J := box j \ box m
  let X := fun σ => likelihood W.copies E e σ * likelihood V.copies J x σ
  let L := likelihood V.copies (box m) x
  have hr : Reach.Ready ν ((s*n:ℕ):ℝ)⁻¹ P.r (s*n) k (Reach.rate/196) (box m) (box m) K :=
    Reach.Ready.initial (fun i _ => V.admissible.locality i (x i))
      (fun i _ σ => (((V.copies i).kernel σ).positive _).le)
      (fun i _ _ => V.admissible i (x i))
  have hx : (fun σ => X σ * factors (box m) K σ) =
      fun σ => likelihood W.copies E e σ * likelihood V.copies (box j) x σ := by
    funext σ
    change (likelihood W.copies E e σ * likelihood V.copies J x σ) *
      likelihood V.copies (box m) x σ = _
    rw [mul_assoc]
    exact congrArg (likelihood W.copies E e σ * ·) (Finset.prod_sdiff hb)
  have hy : (fun σ => (1:ℝ) * factors (box m) K σ) = L := funext fun _ => one_mul _
  have hp (σ) : 0 < X σ * factors (box m) K σ := by
    rw [congrFun hx σ]
    exact mul_pos (likelihood_positive _ _ _ _) (likelihood_positive _ _ _ _)
  have hp' : 0 < ∫ σ, X σ * factors (box m) K σ ∂ν.val.toMeasure := by
    have hu : Function.support (fun σ => X σ * factors (box m) K σ) = Set.univ :=
      Set.eq_univ_of_forall fun σ => (hp σ).ne'
    have hL := (W.admissible.likelihood E e).product (V.admissible.likelihood (box j) x)
    have hi : Integrable (fun σ => X σ * factors (box m) K σ) ν.val.toMeasure := by
      rw [hx]
      exact hL.integrable ν.val
    rw [integral_pos_iff_support_of_nonneg (fun σ => (hp σ).le) hi,hu,measure_univ]
    exact zero_lt_one
  have hq : 0 < ∫ σ, (1:ℝ)*factors (box m) K σ ∂ν.val.toMeasure := by
    rw [hy]
    exact likelihood_integral_pos _ _ _ _
  have hc : ∀ i ∈ E.biUnion (Seam.cell s) ∪ J.biUnion (Seam.cell (s*n)),
      i ∉ (box m).biUnion (Seam.cell (s*n)) := by
    intro i hi
    rcases Finset.mem_union.mp hi with he'|hj
    · exact buffer_disjoint W.pos hn he i he'
    exact Instrument.outside_union (box j) (box j) (box m) (s*n) i (Finset.mem_union_left _ hj)
  have := V.pos
  have H := Reach.explore (by positivity) (inv_mul_cancel₀ (by positivity)) P.positive
    (P.width.trans (P.buffer.trans P.inside)) (by have := Reach.rate_pos; positivity)
    V.applies.2.1 hr hc
    ((W.admissible.likelihood E e).product (V.admissible.likelihood J x))
    (fun _ _ _ => rfl)
    (fun _ => (mul_pos (likelihood_positive _ _ _ _) (likelihood_positive _ _ _ _)).le)
    (fun _ => zero_le_one) hp' hq hf hg
  rw [hx,hy] at H
  exact H

namespace Follows

variable (h : W.Follows V hn t) (a : P.menu.A) {S : Finset Site}
    {f : (Site → P.menu.A) → ℝ}

include h in
theorem aligned_exterior (ho : Odd n) (hk : k ≤ m) (hj : m+2 ≤ j)
    (hc : ∀ i ∈ S, owner n i ∈ box k) (hf : Reads S f) (hg : ∀ z, |f z| ≤ 1)
    (x e : Site → P.menu.A) (anchor : ↥(alignedInput n j) → P.menu.A) :
    let J := alignedInput n j
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    |((region W.conditional J e anchor).observed (T.compile J a).law (box j) x).mean
        (fun z => f (Update.fill J a z)) - W.back hn t V.slot a (box m) x f| ≤
      Reach.budget (k+1) (box m) (box m) := by
  intro J T
  let E := Outside.cube J
  have h₁ := W.limit.observed E e anchor (T.compile J a).law (box j) x
    (fun z => f (Update.fill J a z))
  have ht : T.Realizes W.copies V.copies := h
  have hb : box k ⊆ box m := box_sub hk
  have hb' : box m ⊆ box j := box_sub (by omega)
  have hJ : T.inputs (box j) ⊆ J := (aligned_inputs _ hn ho t _ _).le
  have hS : S ⊆ T.inputs (box k) :=
    fun i hi => ((P.menu.rule V.slot).mem_inputs hn t P.menu.mark i (box k)).mpr (hc i hi)
  have he : T.posteriorAt W.copies a J (box k) x f =
      T.posteriorAt W.copies a (T.inputs (box k)) (box k) x f :=
    funext (T.project W.copies a ((T.inputs_mono (hb.trans hb')).trans hJ) hS
      (Finset.Subset.refl _) hf x)
  have hsub : box (n*(m+2)) ⊆ J :=
    box_sub ((Nat.mul_le_mul_left n hj).trans (Nat.le_add_right _ _))
  apply le_of_tendsto ((h₁.sub tendsto_const_nhds).abs)
  refine .of_forall fun i => ?_
  rw [ht.fixed_reverse ν a (hb.trans hb') hJ hc hf x (E.cells i) e,he,h.reverse a hb hc hf x]
  exact W.spin_aligned V hn x e hb' ((E.avoids i).mono_right hsub)
    ((P.menu.rule V.slot).local_posterior hn t P.menu.mark W.pos W.copies W.copies_sites a k x f)
    (T.posteriorAt_bound W.copies a _ _ _ hg)

end Follows
end UniqueCFT.Report.Allowed
end
