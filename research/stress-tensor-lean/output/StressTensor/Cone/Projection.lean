module

public import StressTensor.Cone.Mask
public import StressTensor.Cone.Spherical
public import StressTensor.Shear.Tilt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Average the third reflection and the axis exchange. Only the spin
character and the first two reflection signs are assumed before averaging.
The result has the same pairings with sector states. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open MeasureTheory UniqueCFT.Radial StressTensor.Shear
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) {x y : Ambient μ}

structure Character (x : Ambient μ) : Prop where
  even : spinLp hμ x = x
  first : reflectLp hμ (axis 0) x = -x
  second : reflectLp hμ (axis 1) x = -x

def half (v : Point 2) (x : Ambient μ) := (1/2 : ℝ) • (x + reflectLp hμ v x)

def complete (x : Ambient μ) := half hμ (axis 1 - axis 0) (half hμ (axis 2) x)

theorem half_fixed (v : Point 2) (x : Ambient μ) : reflectLp hμ v (half hμ v x) = half hμ v x := by
  rw [half,map_smul,map_add,reflectLp_twice,add_comm]

theorem half_pair {v : Point 2} (hy : reflectLp hμ v y = y) (x : Ambient μ) :
    ⟪half hμ v x,y⟫ = ⟪x,y⟫ := by
  have he := (reflectLp hμ v).inner_map_map x y
  rw [hy] at he
  rw [half,real_inner_smul_left,inner_add_left,he]
  ring

theorem complete_pair {z : Space μ} (hz : Sector hμ z) (x : Ambient μ) :
    ⟪complete hμ x,z.val⟫ = ⟪x,z.val⟫ := by
  rw [complete,half_pair hμ hz.on_ambient.swap,half_pair hμ hz.on_ambient.third]

private theorem swap_axis (i : Fin 3) :
    (mirror (axis 1 - axis 0)).motion (axis i) = axis (Equiv.swap 0 1 i) := by
  funext j
  rw [exchange_motion]
  fin_cases i <;> fin_cases j <;> norm_num [axis,Pi.single_apply,Equiv.swap_apply_def]

private theorem third_axis {i : Fin 3} (hi : i ≠ 2) :
    (mirror (axis 2)).motion (axis i) = axis i := by
  rw [mirror_apply,axis_dot,axis_other (Ne.symm hi)]
  simp

private theorem half_odd {v w : Point 2} (hx : reflectLp hμ v x = -x)
    (hy : reflectLp hμ ((mirror w).motion v) x = -x) :
    reflectLp hμ v (half hμ w x) = -half hμ w x := by
  have he : reflectLp hμ v (reflectLp hμ w x) = -reflectLp hμ w x := by
    apply (reflectLp hμ w).injective
    rw [reflect_conj,hy,map_neg,reflectLp_twice]
  rw [half,map_smul,map_add,hx,he,← neg_add,smul_neg]

private theorem half_even (v : Point 2) (h : spinLp hμ x = x) :
    spinLp hμ (half hμ v x) = half hμ v x := by
  rw [half,map_smul,map_add,reflect_spin,h]

variable {hμ}

theorem Character.complete (h : Character hμ x) : LocalSector hμ (Cone.complete hμ x) := by
  let y := half hμ (axis 2) x
  have h1 : reflectLp hμ (axis 0) y = -y :=
    half_odd hμ h.first (by rw [third_axis (by decide),h.first])
  have h2 : reflectLp hμ (axis 1) y = -y :=
    half_odd hμ h.second (by rw [third_axis (by decide),h.second])
  have h3 : reflectLp hμ (axis 2) y = y := half_fixed _ _ _
  refine ⟨half_even hμ _ (half_even hμ _ h.even),half_odd hμ h1 ?_,half_odd hμ h2 ?_,
    ?_,half_fixed _ _ _⟩
  · rw [swap_axis,Equiv.swap_apply_left,h2]
  · rw [swap_axis,Equiv.swap_apply_right,h1]
  · let v := axis 1 - axis 0
    have he : reflectLp hμ (axis 2) (reflectLp hμ v y) = reflectLp hμ v y := by
      apply (reflectLp hμ v).injective
      rw [reflect_conj,reflectLp_twice]
      unfold v
      rw [swap_axis,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),h3]
    change reflectLp hμ (axis 2) (half hμ v y) = half hμ v y
    rw [half,map_smul,map_add,h3,he]

theorem Character.inward (h : Character hμ x) (hs : IsScaleCovariant μ Δ) (t : ℝ) :
    Character hμ (move hs t x) := by
  constructor
  · rw [spinLp_move,h.even]
  · rw [reflectLp_move,h.first,map_neg]
  · rw [reflectLp_move,h.second,map_neg]

theorem sector_character {z : Space μ} (hz : Sector hμ z) : Character hμ z.val :=
  ⟨hz.on_ambient.even,hz.on_ambient.first,hz.on_ambient.second⟩

theorem unit_shell (hs : IsScaleCovariant μ Δ) (x : Ambient μ) :
    shell hs 1 x = (sphere μ).orthogonalProjectionOnto x := by
  rw [shell_apply,Real.log_one,move_zero]

theorem shell_pair (hs : IsScaleCovariant μ Δ) {z : Space μ} (hz : Sector hμ z)
    (x : Ambient μ) : ⟪shell hs 1 (complete hμ x),z⟫ = ⟪x,z.val⟫ := by
  rw [unit_shell,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,complete_pair hμ hz]

end StressTensor.Cone
end
