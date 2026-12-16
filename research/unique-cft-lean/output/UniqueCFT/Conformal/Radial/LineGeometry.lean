module

public import UniqueCFT.Conformal.Radial.Ball
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A translated small sphere lies in a fixed larger sphere.
Varying a single dilation about the latter moves the former along
one coordinate line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter Set
open scoped Topology

def axis (i : Fin 3) : Point 2 := Pi.single i 1

def fraction (a s : ℝ) := (a-s)/(2*a)

theorem radius_axis (i : Fin 3) : radius (axis i) = 1 := by
  simp [radius,axis,Pi.single_apply,ite_pow]

theorem cube_bound {x : Point 2} (hx : ∀ i, x i ∈ Icc 0 1) : radius x ≤ 2 := by
  rw [radius,Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  apply le_trans (b := ∑ _ : Fin 3, (1 : ℝ))
  · exact Finset.sum_le_sum fun i _ => pow_le_one₀ (hx i).1 (hx i).2
  norm_num

theorem center_bound {a : ℝ} (ha : 0 < a) {x : Point 2} (hx : ∀ i, x i ∈ Icc 0 1)
    (i : Fin 3) : 5*a + radius (x + a • axis i) ≤ 2+6*a := by
  have hr := radius_add x (a • axis i)
  rw [radius_scale ha,radius_axis] at hr
  linarith only [hr,cube_bound hx]

theorem seed_bound {a : ℝ} (ha : 0 < a) (x : Point 2) (i : Fin 3) :
    a + radius ((x-a • axis i) - (x+a • axis i)) ≤ 5*a := by
  rw [radius_sub,show (x+a • axis i) - (x-a • axis i) = (2*a) • axis i by module,
    radius_scale (by positivity),radius_axis]
  linarith only [ha]

theorem fraction_zero {a : ℝ} (ha : 0 < a) : fraction a 0 = 1/2 := by
  unfold fraction
  field_simp
  simp

theorem fraction_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < fraction a s ∧ fraction a s ≤ 1 := by
  have hc : Continuous (fraction a) := by unfold fraction; fun_prop
  have ht := hc.tendsto 0
  rw [fraction_zero ha] at ht
  exact (ht.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (ht.eventually_le_const (by norm_num : (1:ℝ)/2 < 1))

theorem line_location {a : ℝ} (ha : 0 < a) (x : Point 2) (i : Fin 3) (s : ℝ) :
    (x+a • axis i) + fraction a s • ((x-a • axis i)-(x+a • axis i)) = x+s • axis i := by
  have he : fraction a s * (2*a) = a-s := div_mul_cancel₀ _ (by positivity)
  rw [show (x-a • axis i)-(x+a • axis i) = -((2*a) • axis i) by module,
    smul_neg,smul_smul,he]
  module

end UniqueCFT.Radial
end
