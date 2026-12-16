module

public import UniqueCFT.Lattice.Report.Insertion.Integral

/-! One derivative numerator, containing all n³ signed rows and
one calibrated change of gain. The expression has two forms, a
conditional fine sum and a single coarse kernel insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {μ : FieldLaw} {K : Kernel P.menu.A} {Δ : ℝ}
    (D : Radial.Step P n w a) (u : Radial.Space P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A)
    (h : Fixed P D.slot μ n D.positive Δ K) (hO : 0 ∈ O)
    (L : Direction P D.slot) (β : ℝ)

def combined (K : Kernel P.menu.A) (Y : TemperedField) :=
  (∑ k : Index n, tableWeight K D u O x Y (rowScore K L Y k)) +
    tableWeight K D u O x Y (gainScore D u x β)

def gainTest (z : Site → P.menu.A) : ℝ := gainScore D u x β (localTable z 0)

theorem gainTest_reads : Reads (Seam.cell n 0) (gainTest D u x β) := by
  intro z z' he
  have hh : localTable (n := n) z 0 = localTable z' 0 :=
    funext fun k => he _ (Formula.offset n 0 k).property
  rw [gainTest,gainTest,hh]

include hO in
theorem combined_factor (K : Kernel P.menu.A) (Δ : ℝ) (X : TemperedField) :
    combined D u O x L β K (fine n D.positive Δ X) =
      response K L n D.positive Δ (D.gain u) β (x 0) X *
        ∏ j ∈ O.erase 0, ∑ t, blockMass K D u x (fine n D.positive Δ X) j t := by
  simp only [combined,table_center K D u O x _ hO]
  rw [← Finset.sum_mul,← add_mul,center_response]

include h hO in
theorem combined_integral :
    Integrable (combined D u O x L β K) μ.toMeasure ∧
      (∫ Y, combined D u O x L β K Y ∂μ.toMeasure) /
          weighted D u O x (priorMass μ K a (cells n O)) (fun _ => 1) =
        (∑ k : Index n, signedBack μ K D u O x (Projection.signed L) k.val) +
          finiteBack μ K D u O x (gainTest D u x β) := by
  obtain ⟨_,_,_,hK⟩ := h.support
  have hr (k : Index n) (_ : k ∈ Finset.univ) := (row_integral D u O x h hO L k).1
  have hs := integrable_finsetSum _ hr
  obtain ⟨hg,he⟩ := table_constant D u O x hK μ (gainScore D u x β)
  refine ⟨hs.add hg,?_⟩
  unfold combined
  rw [integral_add hs hg,integral_finsetSum _ hr,add_div,Finset.sum_div,he]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ =>
    (row_integral D u O x h hO L k).2)

end UniqueCFT.Report.Lift
end
