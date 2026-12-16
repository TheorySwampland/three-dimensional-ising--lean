module

public import UniqueCFT.Lattice.Report.Projection.Instrument
public import UniqueCFT.Lattice.Report.Projection.Parity
import Mathlib.Tactic.Ring

/-! Symmetrizing a signed insertion agrees with symmetrizing its
kernel. Thus every local change of a private observation, including
a nonsymmetric one, disappears after spin averaging and projection
to the quotient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTModel.Ising3D Coupling Lift Entropy.Planar
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K)

include h

theorem negative : MeasurePreserving (fun X => -X) μ.toMeasure μ.toMeasure := by
  obtain ⟨_,_,_,hμ,_⟩ := h.realized
  exact neg_preserving hμ

theorem neg_integral {g : TemperedField → ℝ} (hg : AEStronglyMeasurable g μ.toMeasure) :
    (∫ X, g (-X) ∂μ.toMeasure) = ∫ X, g X ∂μ.toMeasure := by
  have hp := negative h
  have he := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg)
  rw [hp.map_eq] at he
  exact he.symm

theorem record_neg (S : Finset Site) (x : Site → P.menu.A) (X : TemperedField) :
    Lift.record K S (P.menu.flip ∘ x) (-X) = Lift.record K S x X := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_neg,Function.comp_apply,h.flip]

theorem mass_neg (S : Finset Site) (x : Site → P.menu.A) :
    mass μ K S (P.menu.flip ∘ x) = mass μ K S x := by
  obtain ⟨_,_,_,hL⟩ := h.support
  rw [mass,mass,← neg_integral h (bounded_record hL μ S (P.menu.flip ∘ x)).measurable]
  exact integral_congr_ae (.of_forall (record_neg h S x))

theorem insert_integrable (S : Finset Site) (x : Site → P.menu.A) (L : Signed P i) :
    Integrable (fun X => L.val (x 0) X * Lift.record K (S.erase 0) x X) μ.toMeasure := by
  obtain ⟨_,_,_,hL⟩ := h.support
  obtain ⟨C,hC⟩ := L.bounded
  have hl : RecordBound μ.toMeasure (localField (region P i)) (L.val (x 0)) :=
    ⟨(L.localAt _).aestronglyMeasurable,C,.of_forall (hC _)⟩
  exact ((hl.mono (localField_le _)).mul (bounded_record hL μ (S.erase 0) x)).integrable le_rfl

theorem insert_sym (S : Finset Site) (x : Site → P.menu.A) (L : Signed P i) :
    insert μ K S x (signed L.sym) =
      (insert μ K S x L + insert μ K S (P.menu.flip ∘ x) L) / 2 := by
  let g (X : TemperedField) :=
    L.val (P.menu.flip (x 0)) X * Lift.record K (S.erase 0) (P.menu.flip ∘ x) X
  have hg : Integrable g μ.toMeasure := insert_integrable h S (P.menu.flip ∘ x) L
  have hg' : Integrable (fun X => g (-X)) μ.toMeasure := (negative h).integrable_comp_of_integrable hg
  change _ = (_ + ∫ X, g X ∂μ.toMeasure) / 2
  rw [← neg_integral h hg.aestronglyMeasurable,insert,insert,
    ← integral_add (insert_integrable h S x L) hg',← integral_div]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [g,signed,Signed.sym,record_neg h]
  ring


theorem response_sym (L : Signed P i) :
    response h (signed L.sym) =
      fun x => (response h L x + response h L (P.menu.flip ∘ x))/2 := by
  funext x
  apply tendsto_nhds_unique (response_limit h (signed L.sym) x)
  refine (((response_limit h L x).add (response_limit h L (P.menu.flip ∘ x))).div_const 2).congr
    fun m => ?_
  rw [insert_sym h,mass_neg h,← add_div,div_right_comm]

theorem symmetry_response (w : Radial.Weight) (a : P.menu.A) (hw : w.value^2*ratio < 1)
    (L : Signed P i) :
    symmetry P w a (bracket w a (response h L)) = instrument h w a L.sym := by
  obtain ⟨_,hf⟩ := response_decay h L
  rw [symmetry_bracket P w a _ hf hw,instrument,response_sym]

abbrev Target (h : Fixed P i μ n hn Δ K) (w : Radial.Weight) (a : P.menu.A) :=
  Radial.Space P.menu.A ⧸ Scaling.instrumentSpace (instrument h w a)

def observe (w : Radial.Weight) (a : P.menu.A) :
    Radial.Space P.menu.A →L[ℝ] Target h w a :=
  (Scaling.instrument (instrument h w a)).comp (symmetry P w a)

theorem erase_response (w : Radial.Weight) (a : P.menu.A) (hw : w.value^2*ratio < 1)
    (L : Signed P i) :
    observe h w a (bracket w a (response h L)) = 0 := by
  rw [observe,ContinuousLinearMap.comp_apply,symmetry_response h w a hw,
    Scaling.instrument_apply]

end UniqueCFT.Report.Projection
end
