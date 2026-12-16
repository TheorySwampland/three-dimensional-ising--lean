module

public import UniqueCFT.Lattice.Report.Null.Evaluation
public import UniqueCFT.Lattice.Report.Null.Gauge
public import UniqueCFT.Lattice.Report.Projection.Change
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Translation of a rapidly localized observable. Each translate is
continuous in the spatial seminorms, with polynomial growth in the
lattice displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Projection TensorProduct
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle)
open scoped Classical TensorProduct

variable {Y : Type}

theorem translated_bound (i : Site) (f : ↥(localized Y)) (p : ℕ) (z : Probe Y) :
    z.weight^p * |z.read (f.val ∘ shift i)| ≤ 2*(1+(latticeRadius i:ℝ))^p * gauge p f := by
  let w := (1+(latticeRadius i:ℝ))^p
  have hw : 1 ≤ w := one_le_pow₀ (by simp)
  have hg : 0 ≤ gauge p f := apply_nonneg _ _
  cases z with
  | point x =>
    rw [Probe.point_apply,Probe.weight,one_pow,one_mul]
    exact (gauge_point p f _).trans (le_mul_of_one_le_left hg
      (one_le_mul_of_one_le_of_one_le one_le_two hw))
  | variation m x y hxy =>
    rw [Probe.variation_apply,Probe.weight,Function.comp_apply,Function.comp_apply]
    rcases le_total m (latticeRadius i) with hm|hm
    · have hh := (abs_sub _ _).trans (add_le_add
        (gauge_point p f (shift i x)) (gauge_point p f (shift i y)))
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (Nat.cast_le.mpr hm) _) p) hh (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [←two_mul,mul_left_comm,mul_assoc]
    let k := m-latticeRadius i
    have hs : ∀ j ∈ box k, shift i x j = shift i y j := by
      intro j hj
      refine hxy (i+j) (mem_box_iff_latticeRadius_le.mpr ?_)
      have h := radius_triangle (i+j) i 0
      rw [add_sub_cancel_left,sub_zero,sub_zero] at h
      have hj' := mem_box_iff_latticeRadius_le.mp hj
      unfold k at hj'
      omega
    have hu : 1+(m:ℝ) ≤ (1+(latticeRadius i:ℝ)) * (1+(k:ℝ)) := by
      have he : (m:ℝ) = latticeRadius i + (k:ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hm).symm
      linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) (latticeRadius i))
        (Nat.cast_nonneg k)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu p)
      (abs_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (gauge_gap p f hs) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)

def shiftMap (Y : Type) (i : Site) : Module.End ℝ ↥(localized Y) where
  toFun f := ⟨f.val ∘ shift i,fun p =>
    ⟨_,mul_nonneg (by positivity) (apply_nonneg _ _),translated_bound i f p⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftMap_apply (i : Site) (f : ↥(localized Y)) (x : Site → Y) :
    (shiftMap Y i f).val x = f.val (shift i x) := rfl

theorem shiftMap_bound (i : Site) (f : ↥(localized Y)) (p : ℕ) :
    gauge p (shiftMap Y i f) ≤ 2*(1+(latticeRadius i:ℝ))^p * gauge p f :=
  gauge_le _ _ (mul_nonneg (by positivity) (apply_nonneg _ _)) (translated_bound i f p)

theorem shiftMap_pow (Y : Type) (i : Site) (n : ℕ) :
    (shiftMap Y i)^n = shiftMap Y (n • i) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    rw [shiftMap_apply]
    have hx : shift 0 x = x := funext fun j => by simp [Projection.shift]
    rw [hx]
    rfl
  | succ n ih =>
    rw [pow_succ,ih,add_smul,one_smul]
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    rw [mul_apply_eq_comp,shiftMap_apply,shiftMap_apply,shiftMap_apply]
    exact congrArg f.val (funext fun j => congrArg x (add_assoc _ _ _).symm)

def shiftA (A Y : Type) [CommRing A] [Algebra ℝ A] (i : Site) :
    Module.End A (A ⊗[ℝ] ↥(localized Y)) :=
  (shiftMap Y i).baseChange A

theorem shiftA_eval {A : Type} [CommRing A] [Algebra ℝ A] (i : Site)
    (f : A ⊗[ℝ] ↥(localized Y)) (x : Site → Y) :
    eval x (shiftA A Y i f) = eval (shift i x) f := by
  induction f using TensorProduct.inductionOn with
  | tmul c f => rw [shiftA,LinearMap.baseChange_tmul,eval_tmul,shiftMap_apply,eval_tmul]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]

theorem shiftA_pow (A Y : Type) [CommRing A] [Algebra ℝ A] (i : Site) (n : ℕ) :
    (shiftA A Y i)^n = shiftA A Y (n • i) := by
  rw [shiftA,shiftA,←shiftMap_pow]
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    apply LinearMap.ext
    intro f
    induction f using TensorProduct.inductionOn with
    | tmul c f => rfl
    | add f g hf hg => rw [map_add,map_add,hf,hg]
  | succ n ih =>
    rw [pow_succ,pow_succ,ih]
    apply LinearMap.ext
    intro f
    induction f using TensorProduct.inductionOn with
    | tmul c f => rfl
    | add f g hf hg => rw [map_add,map_add,hf,hg]

end UniqueCFT.Report.Null
end
