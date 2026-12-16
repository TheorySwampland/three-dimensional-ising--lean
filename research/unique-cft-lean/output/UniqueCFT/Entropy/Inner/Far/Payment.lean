module

public import UniqueCFT.Entropy.Inner.Far.Bill
public import UniqueCFT.Entropy.Inner.Far.Cover
public import UniqueCFT.Entropy.Inner.Far.Gap
public import UniqueCFT.Entropy.Inner.Radial.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two finite tests at each entry bound the discrepancy of the
two unbounded-side and finite-wing pressures. Nonnegativity holds
before discarding the part outside the selected arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set MeasureTheory Polygon
open scoped ComplexConjugate

variable {g : Column} {r p θ M : ℝ} {S : Finset Site → ℝ}

theorem align_pressure (hf : FlipInvariant S) (r p : ℝ) (A : Set ℂ) (z : ℂ) :
    TwoSided.pressure S A (align r p z) = TwoSided.pressure S (align r p ⁻¹' A) z := by
  let K := (fun w => rotation (-1 : Circle) w + up (r-p)) ⁻¹' A
  have he (w : ℂ) : align r p w = rotation (-1 : Circle) (conj w) + up (r-p) := by
    rw [rotation_apply, Circle.coe_neg,Circle.coe_one,neg_one_mul]
    apply Complex.ext <;> simp only [align,up,Complex.add_re,Complex.add_im,Complex.neg_re,
      Complex.neg_im,Complex.conj_re,Complex.conj_im] <;> ring
  rw [he]
  exact (TwoSided.pressure_motion (A := K) (B := A) S (-1) (up (r-p))
    (fun _ => Iff.rfl) (conj z)).trans (TwoSided.pressure_reflect hf (fun w => by
      rw [mem_preimage,← he]; rfl) z)

theorem align_measurable (r p : ℝ) : Measurable (align r p) :=
  Complex.measurableEquivRealProd.symm.measurable.comp
    (Complex.measurable_re.neg.prodMk ((Complex.measurable_im.add_const r).sub_const p))

theorem shifted_pressure (S : Finset Site → ℝ) (β r p θ : ℝ) :
    TwoSided.pressure S (shifted β r p) (-Shoulder.point r (β/2) (Shoulder.rise r θ) + up p) =
    TwoSided.pressure S (Shoulder.left r (β/2)) (-Shoulder.point r (β/2) (Shoulder.rise r θ)) :=
  TwoSided.pressure_translate S (up p) (fun w => by
    rw [shifted,mem_ofPred_eq,add_sub_cancel_right]) _

namespace Column.Valid

variable (h : g.Valid)
include h

theorem future_subset (hp : p ≤ g.ρ) (r : ℝ) : g.future r p ⊆ (g.top r p)ᶜ := by
  rintro z (hz | hz)
  · exact fun hx => hz.2 (h.top_mono r hp hx)
  exact hz.2

theorem history_subset (hp : 0 ≤ p) (r : ℝ) : g.history r p ⊆ g.top r p :=
  union_subset (fun _ hz => h.top_mono r hp hz.1.2) inter_subset_right

theorem paired_price (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hf : FlipInvariant S) (hr : r ∈ Icc g.N (2*g.N))
    (hp : p ∈ Icc 0 g.ρ) (hθ : θ ∈ sectionArc g.β g.b) :
    columnPrice S g.β g.b r θ ≤ bill S g r (pass r (p,θ)) := by
  have hr' := h.scale.trans_le hr.1
  let z := pass r (p,θ)
  have hi := h.window_history r p
  have hj := g.window_future r p
  have hu := TwoSided.pressure_antitone hs.submod hs.site hj.measurable
    (g.measurable_top r p).compl (h.future_subset hp.2 r) z
  have hv := TwoSided.pressure_antitone hs.submod hs.site hi.measurable
    (g.measurable_top r p) (h.history_subset hp.1 r) z
  rw [TwoSided.pressure_compl] at hu
  have ht : shifted g.β r p ⊆ g.top r p :=
    subset_union_left.trans subset_union_left
  have hc := TwoSided.pressure_antitone hs.submod hs.site (shifted_measurable _ _ _)
    (g.measurable_top r p) ht z
  have ha := TwoSided.pressure_antitone hs.submod hs.site hi.measurable
    ((window_pair g.β g.b r).measurable.preimage (align_measurable r p)) (h.arm hr hp) z
  have hz : align r p z = capPoint r 0 θ := pass_align _ _ _
  have hx : TwoSided.pressure S (shifted g.β r p) z =
      TwoSided.pressure S (Shoulder.left r (g.β/2))
        (-Shoulder.point r (g.β/2) (Shoulder.rise r θ)) := by
    unfold z
    rw [h.pass_active hr' hθ,active,shifted_pressure]
  change TwoSided.pressure S (align r p ⁻¹' pair g.β g.b r) z ≤ _ at ha
  rw [← align_pressure hf, hz] at ha
  rw [hx] at hc
  rw [bill, clock_pass hr' (h.section_quarter hθ),
    rootCost_eq_twoSided hs.submod hs.site he hi,rootCost_eq_twoSided hs.submod hs.site he hj,
    columnPrice, rootCost_eq_twoSided hs.submod hs.site he (window_pair _ _ _)]
  change _ ≤ TwoSided.pressure S (g.history r p) z + TwoSided.pressure S (g.future r p) z
  exact max_le (by linarith only [hu,hv]) (by linarith only [hu,hc,ha])

end Column.Valid
end UniqueCFT.Entropy.Sweep.Inner.Far
end
