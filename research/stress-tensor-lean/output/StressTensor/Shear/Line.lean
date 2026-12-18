module

public import StressTensor.Shear.Direction
import Mathlib.Tactic.Positivity

/-! Align every leading projection with the very same degree-three
direction. The fitted scalar is independent of all outer radii. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x y : Space μ} {F : Ambient μ}

/-- At most one direction at the cubic exponent. This condition makes
no assertion about the existence of a nonzero reading. -/
def Simple : Prop :=
  ∀ x y : Space μ, Sector hμ x → Mode hs 3 x → Sector hμ y → Mode hs 3 y →
    ⟪x,y⟫ = 0 → x ≠ 0 → y = 0

/-- Coefficient on a unit direction at any enclosing sphere. -/
def coefficient (x : Space μ) (r : ℝ) (F : Ambient μ) : ℝ :=
  ⟪x,coordinate hs 3 r F⟫

variable {hμ hs}

theorem mode_smul (hx : Mode hs 3 x) (c : ℝ) : Mode hs 3 (c • x) := by
  intro t ht
  rw [map_smul,hx _ ht,smul_comm]

theorem mode_sub (hx : Mode hs 3 x) (hy : Mode hs 3 y) : Mode hs 3 (x-y) := by
  intro t ht
  rw [map_sub,hx _ ht,hy _ ht,smul_sub]

theorem Direction.unit (hx : Direction hμ hs x) :
    ∃ y : Space μ, Direction hμ hs y ∧ ‖y‖ = 1 := by
  have hp := norm_pos_iff.mpr hx.nonzero
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  exact ⟨_,⟨hx.sector.smul _,mode_smul hx.mode _,
    norm_pos_iff.mp (he.symm ▸ one_pos)⟩,he⟩

theorem Simple.identify (h : Simple hμ hs)
    (hx : Direction hμ hs x) (hn : ‖x‖ = 1) (hy : Sector hμ y) (hm : Mode hs 3 y) :
    y = ⟪x,y⟫ • x := by
  apply sub_eq_zero.mp
  refine h x _ hx.sector hx.mode (hy.sub (hx.sector.smul _))
    (mode_sub hm (mode_smul hx.mode _)) ?_ hx.nonzero
  rw [inner_sub_right,real_inner_smul_right x x,real_inner_self_eq_norm_sq,hn,one_pow,
    mul_one,sub_self]

theorem coefficient_le (hs : IsScaleCovariant μ Δ) (hn : ‖x‖ = 1)
    (hr : 0 < r) (F : Ambient μ) : |coefficient hs x r F| ≤ r^3 * ‖F‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hn,one_mul]
  exact (coordinate_le hs 3 hr F).trans_eq (by norm_cast)

include hμ in
theorem coefficient_independent (x : Space μ) (hr : 0 < r) (hb : r ≤ R)
    (hf : F ∈ localSpace μ (inside r)) :
    coefficient hcf.1 x R F = coefficient hcf.1 x r F := by
  rw [coefficient,coefficient,coordinate_grow hμ hcf _ hr hb hf]

theorem Simple.coordinate_eq (h : Simple hμ hcf.1) (hx : Direction hμ hcf.1 x)
    (hn : ‖x‖ = 1) (hF : LocalSector hμ F) (r : ℝ) :
    coordinate hcf.1 3 r F = coefficient hcf.1 x r F • x := by
  refine h.identify hx hn ?_ ?_
  · exact ((hF.on_shell hcf.1 r).at_level hcf 3).smul _
  · exact mode_smul (component_mode hμ hcf 3 _) _

theorem line_remainder (h : Exclusion hμ hcf.1) (hsim : Simple hμ hcf.1)
    (hx : Direction hμ hcf.1 x) (hn : ‖x‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
      ∀ F ∈ localSpace μ (inside r), LocalSector hμ F →
      ‖predict R F - coefficient hcf.1 x r F • profile hcf.1 x R‖ ≤
        (r/R)^(3+δ) * ‖F‖ := by
  obtain ⟨δ,hδ,he⟩ := predict_remainder hcf h
  refine ⟨δ,hδ,fun r R hr hb F hf hξ => ?_⟩
  have hh := he r R hr hb F hf hξ
  rw [hsim.coordinate_eq hcf hx hn hξ,profile,Submodule.coe_smul_of_tower,
    map_smul,smul_comm] at hh
  exact hh

end StressTensor.Shear
end
