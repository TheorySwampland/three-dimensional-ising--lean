module

public import UniqueCFT.Model.Report.Null.Reweight
public import UniqueCFT.Lattice.Report.Null.Translate
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A finite reading has finite slice sum and commutes exactly
with the physical lattice translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient reading_spec)
open Coupling (shiftLp shift_preserving)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {A : Type} [Fintype A] {K : Kernel A} {R Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2) (a : A) {S : Finset Site} {f : ↥(localized A)}

theorem read_finite (hf : Reads S f.val) :
    (read hμ hcf hL hr a f).val = readField μ hL a S f.val := by
  obtain ⟨m,hm⟩ := (eventually_subset_box S).exists
  have cut (j : ℕ) (hj : m ≤ j) (x : Site → A) : f.val (Radial.cut a j x) = f.val x := by
    exact hf _ _ (fun i hi => cut_box a j x (mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp (hm hi)).trans hj)))
  have hzero (j : ℕ) (hj : j ∉ Finset.range (m+1)) :
      readField μ hL a (box j) (slice a j f) = 0 := by
    rw [Finset.mem_range] at hj
    have hz : slice a j f = 0 := by
      funext x
      cases j with
      | zero => omega
      | succ j =>
        rw [slice_succ,cut (j+1) (by omega),cut j (by omega),sub_self]
        rfl
    change readLinear μ hL a (box j) _ = 0
    rw [hz,map_zero]
  have hsum : f.val = ∑ j ∈ Finset.range (m+1), slice a j f := by
    funext x
    rw [Finset.sum_apply,partial_slice,cut _ le_rfl]
  rw [read_apply,tsum_eq_sum hzero,←field_extend μ hL a hm hf]
  conv_rhs =>
    rw [hsum]
  change _ = readLinear μ hL a (box m) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hs : box j ⊆ box m := fun _ hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  exact (field_extend μ hL a hs (slice_reads a j f)).symm

omit [Fintype A] in
theorem reads_shiftMap (i : Site) (hf : Reads S f.val) :
    Reads (Projection.move i S) (shiftMap A i f).val :=
  fun _ _ he => hf _ _ (fun _ hj => he _ (Finset.mem_image_of_mem (i+·) hj))

theorem read_shiftMap (i : Site) (hf : Reads S f.val) :
    (read hμ hcf hL hr a (shiftMap A i f)).val =
      shiftLp hμ (latticePoint 1 i) (read hμ hcf hL hr a f).val := by
  rw [read_finite hμ hcf hL hr a (reads_shiftMap i hf),read_finite hμ hcf hL hr a hf]
  let hp := shift_preserving hμ (latticePoint 1 i)
  apply Lp.ext
  filter_upwards [readField_ae μ hL a (Projection.move i S) (shiftMap A i f).val,
    Lp.coeFn_compMeasurePreserving (readField μ hL a S f.val) hp,
    hp.quasiMeasurePreserving.ae_eq_comp (readField_ae μ hL a S f.val)]
    with X hx hy hz
  exact hx.trans ((reading_shift K a S f.val i X).trans (hy.trans hz).symm)

end UniqueCFT.Report.Null
end
