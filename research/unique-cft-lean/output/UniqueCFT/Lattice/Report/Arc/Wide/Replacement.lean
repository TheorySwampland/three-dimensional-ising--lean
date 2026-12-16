module

public import UniqueCFT.Lattice.Report.Arc.Wide.Translated

/-! Replacing a rapid representative by an equivalent one changes
neither the conditional ratio of its transported image nor the
spin-averaged ratio. The test on the fine lattice sums before the
residue classes are grouped. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Projection
open Radial (Weight Space)
open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] {n : ℕ} {a : Y}
    {R : Module.End A (Local A Y)} (hn : 0<n)
    (ht : ∀ (i : Site) V, shiftA A Y i (R V) = R (shiftA A Y (n • i) V))
    (hr : R (unit A Y) = unit A Y)
    (x : Site → Y) (l : A →ₗ[ℝ] ℝ)

include hn ht

theorem tested_gap (V : Local A Y) (j : Site) :
    HasSum (tested a x l R (shiftA A Y j V - V)) 0 := by
  have hh := (tested_sum a x l hn ht V).1.hasSum
  have h := ((Equiv.addRight j).hasSum_iff.mpr hh).sub hh
  rw [sub_self] at h
  refine h.congr_fun fun i => ?_
  simp only [tested,Function.comp_apply,Equiv.coe_addRight,map_sub,shift_shift]
  abel

variable [FiniteDimensional ℝ A] {V I : Local A Y}

include hr

theorem tested_zero (h : RapidZero a V) :
    HasSum (tested a x l R V) 0 := by
  obtain ⟨c,Z,hZ⟩ := h.path
  have hu := hasSum_sum (s := Finset.univ)
    (fun i _ => tested_gap (a := a) hn ht x l (Z i) (axis i))
  rw [Finset.sum_const_zero] at hu
  rw [sub_eq_iff_eq_add.mp hZ]
  refine hu.congr_fun fun i => ?_
  simp only [tested,divergence,delta,map_add,map_sum,map_smul,shift_unit,hr,
    eval_unit,add_sub_add_right_eq_sub,Finset.sum_sub_distrib,map_sub]

theorem column_zero (h : RapidZero a V) :
    HasSum (column a x l (R (∑ s ∈ Seam.cell n 0, shiftA A Y s V))) 0 := by
  rw [← (tested_zero hn ht hr x l h).tsum_eq]
  exact (tested_sum a x l hn ht V).2

theorem column_replacement {W : Local A Y} (h : RapidZero a (V-W)) :
    HasSum (fun i => column a x l (transported n R V I) i -
      column a x l (transported n R W I) i) 0 := by
  refine (column_zero hn ht hr x l h).congr_fun fun i => ?_
  simp only [column_eq,transported,map_add,map_sub,Finset.sum_sub_distrib]
  abel

theorem average_replacement {W : Local A Y} (h : RapidZero a (V-W)) (φ : Y → Y) :
    HasSum (fun i => column a x l (spinAverage φ (transported n R V I)) i -
      column a x l (spinAverage φ (transported n R W I)) i) 0 := by
  have H := ((column_replacement (I := I) hn ht hr x l h).add
    ((column_replacement (I := I) hn ht hr (φ ∘ x) l h).sub
      (column_replacement (I := I) hn ht hr (φ ∘ Function.update x 0 a) l h))).const_smul
        (1/2:ℝ)
  rw [sub_zero,add_zero,smul_zero] at H
  refine H.congr_fun fun i => ?_
  simp only [column,change_average,smul_add,smul_sub]
  abel

variable [Fintype Y] {w : Weight} {q : A ⊗[ℝ] Space Y}

theorem replace_root (hV : Ratio w a V q) (φ : Y → Y)
    (h : Ratio w a (spinAverage φ (transported n R ((root w a).baseChange A q) I)) q) :
    Ratio w a (spinAverage φ (transported n R V I)) q := by
  intro l x
  have he := (average_replacement (I := I) hn ht hr x l hV.ordered.gap φ).add (h l x)
  rw [zero_add] at he
  exact he.congr_fun fun i => (sub_add_cancel _ _).symm

end UniqueCFT.Report.Arc.Wide
end
