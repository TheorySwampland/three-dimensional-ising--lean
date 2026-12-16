module

public import UniqueCFT.Lattice.Report.Insertion.Layer
public import UniqueCFT.Lattice.Report.Insertion.Even
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The regularized input can be expanded into exactly even local
layers. Applying the spin average to the truncation error loses a
single fixed operator norm, independent of the truncation depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Filter Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} {m : ℕ} {r C : ℝ} {f : (Site → A) → ℝ}

theorem Reads.local_decay (hf : Reads (box m) f) (hc : 0 ≤ C) (hb : ∀ x, |f x| ≤ C)
    (hr : 0 < r) (hs : r < 1) :
    Decay r (2*C/r^m) f := by
  have he := le_div_self (by positivity : 0 ≤ 2*C) (pow_pos hr m) (pow_le_one₀ hr.le hs.le)
  refine ⟨hr,hs,by positivity,fun x => (hb x).trans ((by linarith : C ≤ 2*C).trans he),?_⟩
  intro k x y hxy
  rcases le_or_gt m k with h|h
  · rw [hf x y (fun j hj => hxy j (mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hj).trans h))),sub_self,abs_zero]
    positivity
  refine (abs_sub _ _).trans ((add_le_add (hb x) (hb y)).trans ?_)
  rw [← two_mul]
  exact (div_mul_cancel₀ (2*C) (pow_pos hr m).ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hs.le h) (by positivity))

theorem Reads.cube_decay (hf : Reads (box m) f) (hc : 0 ≤ C) (hb : ∀ x, |f x| ≤ C)
    (w : Weight) :
    Decay (w.value⁻¹^3) (2*C/(w.value⁻¹^3)^m) f := by
  have hp := inv_pos.mpr w.pos
  exact hf.local_decay hc hb (pow_pos hp _) (pow_lt_one₀ hp.le w.decay (by decide))

namespace Radial.Step

set_option synthInstance.maxHeartbeats 100000 in
theorem evenDerivative_layers (w : Weight) (hw : w.value^8 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
      {a : P.menu.A} (D : Step P n w a) (B : BlockMap P n w a D.slot D.parameter)
      {u : Space P.menu.A}, u ∈ B.domain → ∀ x : Space P.menu.A,
        ∃ V : ℕ → (Site → P.menu.A) → ℝ, ∃ C γ : ℝ, 0 ≤ C ∧ 0 ≤ γ ∧ γ < 1 ∧
          (∀ m, Reads (box m) (V m)) ∧ (∀ m y, V m (P.menu.flip ∘ y) = V m y) ∧
          (∀ m y, |V m y| ≤ C*γ^m) ∧
          ∀ l, ‖D.evenDerivative u x - ∑ m ∈ Finset.range l, bracket w a (V m)‖ ≤ C*γ^l := by
  filter_upwards [derivative_layers w hw] with n hn
  intro ν p P a D B u hu x
  let S := symmetry P w a
  obtain ⟨V,C,γ,hC,hγ,hγ',hr,hb,ht⟩ := hn D B hu (S x)
  let F := fun m y => (V m y + V m (P.menu.flip ∘ y))/2
  have he (m : ℕ) : bracket w a (F m) = S (bracket w a (V m)) :=
    (symmetry_bracket P w a _ ((hr m).cube_decay (by positivity) (hb m) w) w.cube_decay).symm
  refine ⟨F,max C (‖S‖*C),γ,hC.trans (le_max_left _ _),hγ,hγ',?_,?_,?_,?_⟩
  · intro m y z hyz
    exact congrArg (· / (2:ℝ)) (congrArg₂ (· + ·) (hr m y z hyz)
      (hr m _ _ (fun j hj => congrArg P.menu.flip (hyz j hj))))
  · intro m y
    have hy : P.menu.flip ∘ P.menu.flip ∘ y = y := funext fun j => P.menu.involutive (y j)
    unfold F
    rw [hy,add_comm]
  · intro m y
    unfold F
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hγ m))
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (hb m y) (hb m _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (add_self_div_two _)
  intro l
  simp_rw [he]
  rw [← map_sum,evenDerivative_apply]
  change ‖S _ - S _‖ ≤ _
  rw [← map_sub]
  exact (S.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (ht l) (norm_nonneg _)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg hγ _))))

end Radial.Step
end UniqueCFT.Report
end
