module

public import UniqueCFT.Lattice.Report.Insertion.Score
public import UniqueCFT.Lattice.Report.Lift.SignedBack

/-! Identification of both finite reverse numerators with integrals
of a single table expression. A signed row insertion is integrated
using the unchanged law on every other fine site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D Response.Block
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {i : P.menu.I}
    {μ : FieldLaw} {K : Kernel P.menu.A} {Δ : ℝ} {hn : 0 < n}
    (D : Radial.Step P n w a) (u : Radial.Space P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A)

theorem table_integral (F : TemperedField → Table n P.menu.A → ℝ)
    (hi : ∀ z : Site → P.menu.A, Integrable (fun Y =>
      record K (cells n O) z Y * F Y (localTable z 0)) μ.toMeasure) :
    Integrable (fun Y => tableWeight K D u O x Y (F Y)) μ.toMeasure ∧
      (∫ Y, tableWeight K D u O x Y (F Y) ∂μ.toMeasure) =
        ∑ z : ↥(cells n O) → P.menu.A,
          (∫ Y, record K (cells n O) (Update.fill _ a z) Y *
            F Y (localTable (Update.fill _ a z) 0) ∂μ.toMeasure) *
            factor D u O x (Update.fill _ a z) := by
  let g (z : ↥(cells n O) → P.menu.A) (Y : TemperedField) :=
    record K (cells n O) (Update.fill _ a z) Y * F Y (localTable (Update.fill _ a z) 0)
  let c (z : ↥(cells n O) → P.menu.A) := factor D u O x (Update.fill _ a z)
  have he (Y) : tableWeight K D u O x Y (F Y) = ∑ z, g z Y * c z := by
    exact Finset.sum_congr rfl fun z _ => by unfold g c; ring
  have hg (z) (_ : z ∈ Finset.univ) : Integrable (fun Y => g z Y * c z) μ.toMeasure :=
    (hi _).mul_const _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hg,?_⟩
  rw [integral_finsetSum _ hg]
  exact Finset.sum_congr rfl fun z _ => integral_mul_const _ _

theorem table_constant {R : ℝ} (hL : Local K R) (μ : FieldLaw)
    (F : Table n P.menu.A → ℝ) :
    Integrable (fun Y => tableWeight K D u O x Y F) μ.toMeasure ∧
      (∫ Y, tableWeight K D u O x Y F ∂μ.toMeasure) =
        weighted D u O x (priorMass μ K a (cells n O)) (fun z => F (localTable z 0)) := by
  have hi (z : Site → P.menu.A) := ((Projection.bounded_record hL μ (cells n O) z).integrable
    le_rfl).mul_const (F (localTable z 0))
  obtain ⟨ht,he⟩ := table_integral D u O x (fun _ => F) hi
  refine ⟨ht,he.trans ?_⟩
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_mul_const,priorMass,Projection.mass]
  ring

theorem row_record (hO : 0 ∈ O) (K : Kernel P.menu.A) (L : Direction P i) (k : Index n)
    (z : Site → P.menu.A) (Y : TemperedField) :
    record K (cells n O) z Y * rowScore K L Y k (localTable z 0) =
      L.val (z k.val) (Coupling.shift (latticePoint 1 k.val) Y) *
        record K ((cells n O).erase k.val) z Y := by
  have hk : k.val ∈ cells n O := Finset.mem_biUnion.mpr ⟨0,hO,k.property⟩
  rw [localTable_zero,record,rowScore,← Finset.mul_prod_erase _ _ hk,mul_right_comm]
  dsimp only
  rw [mul_div_cancel₀ _ (Law.positive _ _).ne']
  rfl

variable (h : Fixed P i μ n hn Δ K)

include h in
theorem row_integrable (hO : 0 ∈ O) (L : Direction P i) (k : Index n)
    (z : Site → P.menu.A) : Integrable (fun Y =>
      record K (cells n O) z Y * rowScore K L Y k (localTable z 0)) μ.toMeasure := by
  obtain ⟨_,_,_,hL⟩ := h.support
  obtain ⟨_,_,_,hμ,_⟩ := h.realized
  simp_rw [row_record O hO]
  apply (Projection.bounded_record hL μ _ _).mul_integrable
  exact (Coupling.shift_preserving hμ (latticePoint 1 k.val)).integrable_comp_of_integrable
    ((L.mem μ (z k.val)).integrable (by norm_num))

include h in
theorem row_integral (hO : 0 ∈ O) (L : Direction P i) (k : Index n) :
    Integrable (fun Y => tableWeight K D u O x Y (rowScore K L Y k)) μ.toMeasure ∧
      (∫ Y, tableWeight K D u O x Y (rowScore K L Y k) ∂μ.toMeasure) /
        weighted D u O x (priorMass μ K a (cells n O)) (fun _ => 1) =
          signedBack μ K D u O x (Projection.signed L) k.val := by
  obtain ⟨hi,he⟩ := table_integral D u O x (fun Y => rowScore K L Y k)
    (row_integrable O h hO L k)
  refine ⟨hi,?_⟩
  rw [he,signedBack]
  simp_rw [row_record O hO]
  rfl

end UniqueCFT.Report.Lift
end
