module

public import UniqueCFT.Entropy.Repair.Join.Link

/-! Joint measurability of a signed reading in the local frame,
including the complement used on the negative arcs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Link

open Geometry Geometry.CapGraph Sweep Set MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {R r N s β φ : X → ℝ} {a : ℝ} (j : Link)

theorem signed_measurable (hR : Measurable R) (hr : Measurable r) :
    Measurable (fun x => j.signed (R x) (r x)) := by
  unfold signed
  cases j.role <;> first | exact hr | exact hR.neg

theorem opposite_measurable (hR : Measurable R) (hr : Measurable r) :
    Measurable (fun x => j.opposite (R x) (r x)) := by
  unfold opposite
  cases j.role <;> first | exact hr | exact hR | exact hR.add (hr.const_mul 2)

private theorem sign_measurable (hs : Measurable s) : Measurable (fun x => sign (s x)) := by
  unfold sign
  exact Measurable.ite (measurableSet_lt hs measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hs) measurable_const measurable_const)

private theorem frame_measurable {p : X → Plane} {z : X → ℂ} (θ δ : ℝ)
    (hN : Measurable N) (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun x => frame (N x) (p x) θ (s x) δ (z x)) := by
  have hh : Measurable (fun x => face (s x) δ (z x)) :=
    Complex.measurableEquivRealProd.symm.measurable.comp
      (((Complex.measurable_re.comp hz).const_mul (-δ)).prodMk
        ((sign_measurable hs).mul (Complex.measurable_im.comp hz)))
  exact (continuous_turn.measurable.comp (measurable_const.prodMk hh)).add
    (continuous_asComplex.measurable.comp (hN.smul hp))

theorem side_measurable (hN : Measurable N) (hR : Measurable R) (hr : Measurable r) (a : ℝ) :
    MeasurableSet {p : X × ℂ | p.2 ∈ j.side (N p.1) (R p.1) (r p.1) a} := by
  have hm := (j.measurable a).comp (hR.prodMk hr)
  have hs := j.signed_measurable hR hr
  have hf := frame_measurable (j.bearing a) j.direction
    (hN.comp (@measurable_fst X ℂ _ _)) (hm.comp measurable_fst) (hs.comp measurable_fst)
    measurable_snd
  have hh := ((((hN.mul hR).prodMk (hN.mul hr)).comp measurable_fst).prodMk hf)
    (FourArc.measurable_region a)
  have he : MeasurableSet {p : X × ℂ | 0 < j.signed (R p.1) (r p.1)} :=
    measurableSet_lt measurable_const (hs.comp measurable_fst)
  have ht := (he.inter hh).union (he.compl.inter hh.compl)
  convert ht using 1
  ext p
  by_cases hp : 0 < j.signed (R p.1) (r p.1)
  · simp only [side,localSide,Repair.side,mem_preimage,mem_union,mem_inter_iff,
      mem_compl_iff,mem_ofPred_eq,Function.comp_apply,hp,ite_true,true_and,not_true_eq_false,
      false_and,or_false]
    rfl
  simp only [side,localSide,Repair.side,mem_preimage,mem_union,mem_inter_iff,
    mem_compl_iff,mem_ofPred_eq,Function.comp_apply,hp,ite_false,false_and,not_false_eq_true,
    true_and,false_or]
  rfl

theorem compared_measurable (hN : Measurable N) (hR : Measurable R) (hr : Measurable r)
    (hb : Measurable β) (a : ℝ) :
    MeasurableSet {p : X × ℂ | p.2 ∈ j.compared (N p.1) (R p.1) (r p.1) a (β p.1)} := by
  have hv := hN.mul (continuous_abs.measurable.comp (j.signed_measurable hR hr))
  have hu := hN.mul (j.opposite_measurable hR hr)
  have hs := j.side_measurable hN hR hr a
  unfold compared
  cases j.enlarge
  · exact hs
  exact hs.union (Shoulder.measurable_joint hv hb hu hb)

theorem difference_measurable (S : Finset Site → ℝ)
    (hN : Measurable N) (hR : Measurable R) (hr : Measurable r) (hb : Measurable β)
    (hφ : Measurable φ) (a : ℝ) :
    Measurable (fun x =>
      let A := j.compared (N x) (R x) (r x) a (β x)
      let v := N x * |j.signed (R x) (r x)|
      let u := N x * j.opposite (R x) (r x)
      |readAt S A v (β x) (φ x) - readAt S (Shoulder.joint v (β x) u (β x)) v (β x) (φ x)|) := by
  have hv := hN.mul (continuous_abs.measurable.comp (j.signed_measurable hR hr))
  have hu := hN.mul (j.opposite_measurable hR hr)
  have hz := (Shoulder.measurable_point hv hb
    (hv.mul ((measurable_const (a := (1:ℝ))).sub (measurable_cos.comp hφ)))).neg
  exact continuous_abs.measurable.comp
    ((TwoSided.measurable_pressure S (j.compared_measurable hN hR hr hb a) hz).sub
      (TwoSided.measurable_pressure S (Shoulder.measurable_joint hv hb hu hb) hz))

end UniqueCFT.Entropy.Repair.Join.Link
end
