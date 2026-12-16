module

public import UniqueCFT.Lattice.Report.Polymer.ExteriorFactor
public import UniqueCFT.Lattice.Report.BlockConditional

/-! Freeze arbitrary fine letters outside the trial box. Their
indicator is exterior to the active coarse cells, and the weighted
hidden law then sums to the exact finite block conditional law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Frame

open QFTModel.Ising3D Filter MeasureTheory
open Instrument (blockLaw likelihood overwrite)
open Response.Block (owner)
open Radial.Step (input)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} {U E : Finset Site} (F : Frame D s)

def frozen (D : Radial.Step P n w a) (s : ℕ) (E : Finset Site) (x : Cells P.menu.A s n) :=
  if ∀ i ∈ E, reader D s i (x (owner n i)) = a then (1:ℝ) else 0

theorem frozen_nonneg (D : Radial.Step P n w a) (s : ℕ) (E : Finset Site)
    (x : Cells P.menu.A s n) : 0 ≤ frozen D s E x := by
  unfold frozen
  split <;> norm_num

theorem frozen_independent (D : Radial.Step P n w a) (s : ℕ)
    (hE : Disjoint E (input n j)) (x y : Cells P.menu.A s n)
    (he : ∀ i, i ∉ box j → x i = y i) : frozen D s E x = frozen D s E y := by
  have h (i) (hi : i ∈ E) : x (owner n i) = y (owner n i) :=
    he _ (fun ho => Finset.disjoint_left.mp hE hi
      (Update.cell_inputs_subset D.rule D.positive 0 P.menu.mark j
        ((D.rule.mem_inputs D.positive 0 P.menu.mark _ _).mpr ho)))
  have hh : (∀ i ∈ E, reader D s i (x (owner n i)) = a) ↔
      (∀ i ∈ E, reader D s i (y (owner n i)) = a) :=
    forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  simp only [frozen,hh]

theorem frozen_microscope (D : Radial.Step P n w a) (s : ℕ)
    (hE : Disjoint E (input n j)) (x : Cells P.menu.A s n) (z : ↥(input n j) → P.menu.A) :
    (if ∀ i ∈ E ∪ input n j, reader D s i (x (owner n i)) =
        overwrite (input n j) (fun _ => a) z i then (1:ℝ) else 0) =
      frozen D s E x * (if microscope D s j x = z then 1 else 0) := by
  have hi : (∀ i ∈ E ∪ input n j, reader D s i (x (owner n i)) =
        overwrite (input n j) (fun _ => a) z i) ↔
      (∀ i ∈ E, reader D s i (x (owner n i)) = a) ∧ microscope D s j x = z := by
    constructor
    · intro h
      refine ⟨fun i he => ?_,funext fun i => ?_⟩
      · exact (h i (Finset.mem_union_left _ he)).trans
          (dite_eq_right (Finset.disjoint_left.mp hE he))
      · exact (h i.val (Finset.mem_union_right _ i.property)).trans
          (Instrument.overwrite_val _ _ _)
    · rintro ⟨h,rfl⟩ i hi
      rcases Finset.mem_union.mp hi with he|hn
      · exact (h i he).trans (by simp [overwrite,Finset.disjoint_left.mp hE he])
      exact (Instrument.overwrite_val (fun _ => a) (microscope D s j x) ⟨i,hn⟩).symm
  simp only [hi,frozen]
  by_cases h : microscope D s j x = z <;> simp [h]

theorem microscope_law (hE : Disjoint E (input n j))
    (hU : ∀ i ∈ E ∪ input n j, owner n i ∈ U) (z : ↥(input n j) → P.menu.A) :
    (∑ t : Patch (Cell P.menu.A s n) U,
      let x := fill (initial a s n) t
      F.fineMass U x * frozen D s E x * (if microscope D s j x = z then 1 else 0)) =
      (blockLaw F.W.copies ν.val (input n j) E (fun _ => a)).mass z *
        (∫ σ, likelihood F.W.copies E (fun _ => a) σ ∂ν.val.toMeasure) := by
  refine Eq.trans ?_ ((F.private_law _ hU (overwrite (input n j) (fun _ => a) z)).trans ?_)
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [frozen_microscope D s hE,mul_assoc]
  simp only [blockLaw,Instrument.conditioned,
    div_mul_cancel₀ _ (Instrument.likelihood_integral_pos F.W.copies ν.val E (fun _ => a)).ne']
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  rw [likelihood,Finset.prod_union hE]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi =>
    congrArg ((F.W.copies i).kernel σ).mass
      (dite_eq_right (Finset.disjoint_left.mp hE hi))) ?_
  rw [← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun i _ => congrArg ((F.W.copies i.val).kernel σ).mass
    (Instrument.overwrite_val _ _ i)

theorem microscope_sum (hE : Disjoint E (input n j))
    (hU : ∀ i ∈ E ∪ input n j, owner n i ∈ U) (g : (↥(input n j) → P.menu.A) → ℝ) :
    (∑ z : Patch (Cell P.menu.A s n) U,
      let x := fill (initial a s n) z
      F.fineMass U x * g (microscope D s j x) * frozen D s E x) =
    (blockLaw F.W.copies ν.val (input n j) E (fun _ => a)).mean g *
      (∫ σ, likelihood F.W.copies E (fun _ => a) σ ∂ν.val.toMeasure) := by
  rw [Law.mean,Finset.sum_mul]
  simp_rw [mul_right_comm _ (g _) (∫ σ, likelihood F.W.copies E (fun _ => a) σ ∂ν.val.toMeasure),
    ← F.microscope_law hE hU,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite,mul_right_comm]

end UniqueCFT.Report.Polymer.Frame
end
