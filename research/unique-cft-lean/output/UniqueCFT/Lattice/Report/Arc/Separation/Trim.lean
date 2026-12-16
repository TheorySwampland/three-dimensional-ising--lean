module

public import UniqueCFT.Lattice.Report.Arc.Separation.Finite
public import UniqueCFT.Lattice.Report.Arc.Separation.Upgrade
public import UniqueCFT.Lattice.Report.Null.Dense
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! Truncating a fixed input at a radius comparable with the separation
gives rapid convergence in every spatial gauge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial TensorProduct
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [CommRing A] [Algebra ℝ A]

def cutMap (a : Y) (k : ℕ) : Module.End ℝ ↥(localized Y) where
  toFun := boxCut a k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def truncate (a : Y) (k : ℕ) : Module.End A (A ⊗[ℝ] ↥(localized Y)) :=
  (cutMap a k).baseChange A

theorem truncate_apply (a : Y) (k : ℕ) (F : A ⊗[ℝ] ↥(localized Y)) (x : Site → Y) :
    eval x (truncate a k F) = eval (cut a k x) F := by
  induction F using TensorProduct.inductionOn with
  | tmul c f => rw [truncate,LinearMap.baseChange_tmul,eval_tmul,eval_tmul]; rfl
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]

theorem truncate_reads (a : Y) (k : ℕ) (F : A ⊗[ℝ] ↥(localized Y)) :
    ReadsBox k (truncate a k F) := by
  intro x y hxy
  rw [truncate_apply,truncate_apply]
  have he : (around 0 k).restrict x = (around 0 k).restrict y :=
    funext fun z => hxy _ (mem_box_iff_latticeRadius_le.mpr
      (by simpa only [sub_zero] using mem_around.mp z.property))
  rw [cut,cut,he]

theorem gauge_cut (a : Y) (k p : ℕ) (f : ↥(localized Y)) :
    Null.gauge p (cutMap a k f) ≤ Null.gauge p f := by
  refine gauge_le _ _ (apply_nonneg _ _) fun z => ?_
  cases z with
  | point x =>
    rw [Probe.point_apply,Probe.weight,one_pow,one_mul]
    exact gauge_point p f (cut a k x)
  | variation m x y hxy =>
    rw [Probe.variation_apply,Probe.weight]
    rcases le_total m k with h|h
    · change _ * |f.val (cut a k x) - f.val (cut a k y)| ≤ _
      refine gauge_gap p f fun i hi => ?_
      have hu := mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans h)
      rw [cut_box _ _ _ hu,cut_box _ _ _ hu,hxy i hi]
    have he : (cutMap a k f).val x = (cutMap a k f).val y :=
      boxCut_reads a k f x y (fun i hi => hxy _ (mem_box_iff_latticeRadius_le.mpr
        ((mem_box_iff_latticeRadius_le.mp hi).trans h)))
    rw [he,sub_self,abs_zero,mul_zero]
    exact apply_nonneg _ _

theorem truncated_rows (s : Scale ι) (a : Y) (k : ι → ℕ) (F : A ⊗[ℝ] ↥(localized Y)) :
    s.coarse.Rows (fun i => truncate a (k i) F) := by
  intro l p
  simp only [truncate,coefficient_baseChange]
  refine (s.constant (Null.gauge p (coefficient l F))).le fun i => ?_
  rw [abs_of_nonneg (apply_nonneg _ _)]
  exact gauge_cut _ _ _ _

theorem trim_error (a : Y) {k : ι → ℕ} (hk : near s k) (F : A ⊗[ℝ] ↥(localized Y)) :
    s.Rows (fun i => F - truncate a (k i) F) := by
  let _ : Nonempty Y := ⟨a⟩
  refine Scale.upgrade ((s.const_rows F).sub (truncated_rows s a k F)) ?_
  intro l
  obtain ⟨K,hK,hu⟩ := hk
  refine ⟨0,fun N => ⟨K^N*Null.gauge N (coefficient l F),
    mul_nonneg (pow_nonneg hK _) (apply_nonneg _ _),?_⟩⟩
  rintro ⟨i,x⟩
  simp only [Scale.pull,Function.comp_apply,pow_zero,mul_one,map_sub,truncate_apply,eval_coefficient]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.gap_pos i).le (hu i) N)
    (abs_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (gauge_gap N (coefficient l F)
    (fun _ hi => (cut_box a (k i) x hi).symm)) (pow_nonneg hK _)

end UniqueCFT.Report.Arc.Separation
end
