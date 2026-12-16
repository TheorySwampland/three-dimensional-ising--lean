module

public import UniqueCFT.Lattice.Report.Arc.Wide.Column
public import UniqueCFT.Lattice.Report.Arc.RatioSpin
public import UniqueCFT.Lattice.Report.Speed.Residue
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith

/-! A change at one output letter tests a sum over all fine
translations. This sum is absolutely convergent on rapid readings,
so its value is insensitive to a fine translation or a divergence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null _root_.UniqueCFT.Report.Arc.Path Projection Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_symm)
open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] {n : ℕ} (a : Y) (x : Site → Y)
    (l : A →ₗ[ℝ] ℝ)

theorem shift_summable (F : ↥(localized Y)) :
    Summable (fun i => change a F.val i x) := by
  refine Summable.of_norm_bounded (tail_summable.mul_left (Path.size F 5)) fun i => ?_
  rw [Real.norm_eq_abs]
  apply majorize
  have hh : 0 ≤ gauge 5 F := apply_nonneg _ _
  unfold Path.scale Path.size change
  cases h : latticeRadius i with
  | zero =>
    rw [Nat.cast_zero,add_zero,one_pow,one_mul]
    refine (abs_sub _ _).trans ((add_le_add (gauge_point 5 F _) (gauge_point 5 F _)).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hh
  | succ m =>
    have hev (k : Site) (hk : k ∈ box m) :
        shift i x k = shift i (Function.update x 0 a) k := by
      refine (Function.update_of_ne (show i+k ≠ 0 from ?_) _ _).symm
      intro he
      have he' : k = 0 - i := by rw [← he, add_sub_cancel_left]
      have hu := mem_box_iff_latticeRadius_le.mp hk
      rw [he',radius_symm,sub_zero,h] at hu
      omega
    have h₁ : 1+((m+1:ℕ):ℝ) ≤ 2*(1+(m:ℝ)) := by push_cast; linarith
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 5)
      (abs_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul (by norm_num) (gauge_gap 5 F hev) (by positivity) (by positivity)

def tested (R : Module.End A (Local A Y)) (V : Local A Y) (i : Site) :=
  l (eval x (R (shiftA A Y i V)) - eval (Function.update x 0 a) (R (shiftA A Y i V)))

variable {R : Module.End A (Local A Y)} (hn : 0 < n)
    (ht : ∀ (i : Site) V, shiftA A Y i (R V) = R (shiftA A Y (n • i) V))

include hn ht

theorem tested_sum (V : Local A Y) :
    Summable (tested a x l R V) ∧
    HasSum (column a x l (R (∑ s ∈ Seam.cell n 0, shiftA A Y s V)))
      (∑' i, tested a x l R V i) := by
  have hh (s : Site) (i : Site) : tested a x l R V (s + n • i) =
      column a x l (R (shiftA A Y s V)) i := by
    rw [tested,column_eq,ht,shift_shift,add_comm s]
  have hs (s : Index n) : Summable (fun i : Site => tested a x l R V (s.val + n • i)) :=
    (shift_summable a x (coefficient l (R (shiftA A Y s.val V)))).congr fun i => (hh _ i).symm
  obtain ⟨hu,he⟩ := sum_by_index hn hs
  refine ⟨hu,?_⟩
  rw [he]
  refine (hasSum_sum (s := Finset.univ) (fun k _ => (hs k).hasSum)).congr_fun fun i => ?_
  simp_rw [hh]
  rw [← Finset.sum_coe_sort]
  simp only [column_eq,map_sum,map_sub,Finset.sum_sub_distrib]

end UniqueCFT.Report.Arc.Wide
end
