module

public import UniqueCFT.Lattice.Report.Null.Resampling.RelabelEnergy
public import UniqueCFT.Lattice.Report.Null.Resampling.Nested

/-! Relabeling commutes with every deformed box projection. Since
it also preserves the rapid seminorm bounds, it leaves the full
deformed invisible space invariant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Relabel

open QFTModel.Ising3D Radial Instrument Resampling
open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] (r : Relabel Y)

theorem reading_eval (x : Site → Y) (f : A ⊗[ℝ] ↥(localized Y)) :
    eval x (r.reading.baseChange A f) = eval (r.table x) f := by
  induction f using TensorProduct.inductionOn with
  | tmul c f => rw [LinearMap.baseChange_tmul,eval_tmul,eval_tmul,reading_apply]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]

theorem reading_preserves (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] :
    ((localRapid Y).tensor A).Preserves (fun _ => r.reading.baseChange A) := by
  intro u hu l
  simp only [coefficient_baseChange]
  intro d p
  obtain ⟨C,hC,hb⟩ := (hu l) d p
  refine ⟨C,hC,fun k z => ?_⟩
  cases z with
  | point x => exact hb k (.point (r.table x))
  | variation m x y he =>
    exact hb k (.variation m (r.table x) (r.table y) (fun i hi =>
      congrArg r.letter (he _ (r.box_symm m i hi))))

variable [Fintype Y] [FiniteDimensional ℝ A] {r} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y}

theorem SymmetricRing.project_eq (h : r.SymmetricRing w q) (hv : RegularEnergy w a q)
    (B : Base A) (k : ℕ) (f : A ⊗[ℝ] ↥(localized Y)) :
    r.reading.baseChange A (project B w a q k f) =
      project B w a q k (r.reading.baseChange A f) := by
  refine eval_ext fun x => ?_
  rw [reading_eval,project_apply,project_apply]
  symm
  refine Fintype.sum_equiv (r.word k) _ _ fun z => ?_
  rw [reading_eval,h.mass_eq hv,overwrite_table]

theorem SymmetricRing.preserves (h : r.SymmetricRing w q) (hv : RegularEnergy w a q)
    (B : Base A) (f : A ⊗[ℝ] ↥(localized Y)) (hf : f ∈ extended B w a q) :
    r.reading.baseChange A f ∈ extended B w a q := by
  change (fun k => project B w a q k (r.reading.baseChange A f)) ∈
    ((localRapid Y).tensor A).sequences
  simp only [← h.project_eq hv]
  exact r.reading_preserves A (fun k => project B w a q k f) hf

end UniqueCFT.Report.Null.Relabel
end
