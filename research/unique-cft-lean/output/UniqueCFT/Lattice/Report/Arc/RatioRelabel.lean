module

public import UniqueCFT.Lattice.Report.Arc.RatioSpin
public import UniqueCFT.Lattice.Report.Spatial.LayerBracket

/-! A relabeling preserves every coefficient ratio when its radial
state is symmetric. The origin is reanchored before translating the
local insertion, which avoids any assumption on the reference letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Projection
open Radial (Weight Space read)
open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    {w : Weight} {a : Y} {V : Local A Y} {q : A ⊗[ℝ] Space Y}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

theorem Ratio.anchor (h : Ratio w a V q) (l : A →ₗ[ℝ] ℝ) (x : Site → Y) :
    read w (Function.update x 0 a) (coefficient l q) = 0 := by
  have hh := h l (Function.update x 0 a)
  simp only [change,Function.update_idem,sub_self] at hh
  exact hh.unique hasSum_zero

theorem Ratio.relabel (h : Ratio w a V q) {r : Relabel Y}
    (hs : r.SymmetricRing w q) : Ratio w a (r.reading.baseChange A V) q := by
  intro l x
  have he := hs l x (x 0) a
  rw [r.table_zero_change,r.table_zero_change,Function.update_eq_self,h.anchor,sub_zero] at he
  have hh := (h l (r.table x)).sub (h l (r.table (Function.update x 0 a)))
  rw [he] at hh
  have hu : Function.update (r.table (Function.update x 0 a)) 0 a =
      Function.update (r.table x) 0 a := by rw [←r.table_zero_change,Function.update_idem]
  refine (r.site.hasSum_iff.mpr hh).congr_fun fun i => ?_
  simp only [change,hu,sub_sub_sub_cancel_right,coefficient_baseChange,Relabel.reading_apply,
    Relabel.table_shift,Function.comp_apply]

theorem Ratio.spin_average (h : Ratio w a V q) {φ : Y → Y} {hi : Function.Involutive φ}
    (hs : (Relabel.spin φ hi).SymmetricRing w q) : Ratio w a (spinAverage φ V) q := by
  have hv : Ratio w a ((tableSpin φ).baseChange A V) q := h.relabel (r := Relabel.spin φ hi) hs
  intro l x
  have he := ((h l x).add (hv l x)).const_smul (1/2:ℝ)
  rw [← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul] at he
  refine he.congr_fun fun i => ?_
  simp only [spinAverage,change,map_smul,map_add,Submodule.coe_smul,Submodule.coe_add,
    Pi.smul_apply,Pi.add_apply,← smul_sub,add_sub_add_comm,one_div]

theorem Ratio.group_mean {G : Type} [Group G] [Fintype G] {U : G → Local A Y}
    (h : ∀ g, Ratio w a (U g) q) :
    Ratio w a ((Fintype.card G:ℝ)⁻¹ • ∑ g, U g) q := by
  intro l x
  have he := (hasSum_sum (s := Finset.univ) (fun g _ => h g l x)).const_smul
    (Fintype.card G:ℝ)⁻¹
  have hc : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ hc,one_smul] at he
  refine he.congr_fun fun i => ?_
  simp only [change,map_smul,map_sum,Submodule.coe_smul,Submodule.coe_sum,
    Pi.smul_apply,Finset.sum_apply,← smul_sub,Finset.sum_sub_distrib]

end UniqueCFT.Report.Arc
end
