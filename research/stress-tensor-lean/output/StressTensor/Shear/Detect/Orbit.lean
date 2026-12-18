module

public import StressTensor.Shear.Detect.Frame
public import StressTensor.Shear.Fusion.Basic
import Mathlib.Tactic.Linarith

/-!
If the tilted difference were invisible, the full third-level projection
of a magnetic pair would be independent of direction.  Its pairing with
any shear would consequently vanish, even after translation and dilation.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation Fusion Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) {D : ShellData μ} {e : Point 2} {u : Space μ}

theorem projection_constant (hf : PairFrame hμ hcf.1 D) (hn : ¬ Visible hcf.1 D)
    (he : radius e = 1) :
    component hcf.1 3 (record hcf.1 D e) = component hcf.1 3 (record hcf.1 D (axis 0)) := by
  apply frame_constant (fun x => component hcf.1 3 (record hcf.1 D x)) _ _ he
  · intro v x y hx hy h
    rw [hf.mirror _ _ hx,hf.mirror _ _ hy,← component_reflect hμ hcf,
      ← component_reflect hμ hcf,h]
  · have hz := not_ne_iff.mp hn
    rw [coordinate_apply,difference,map_sub,map_sub] at hz
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
      (Real.rpow_pos_of_pos zero_lt_two _).ne')

theorem record_orthogonal (hf : PairFrame hμ hcf.1 D) (hn : ¬ Visible hcf.1 D)
    (he : radius e = 1) (hs : Sector hμ u) (hu : Mode hcf.1 3 u) :
    ⟪record hcf.1 D e,u⟫ = 0 := by
  have h₁ : (mirror (axis 1)).motion (axis 0) = axis 0 := by
    rw [mirror_apply,dot_axis,axis_other (by decide)]
    simp
  let F := component hcf.1 3 (record hcf.1 D (axis 0))
  have hF : reflect hμ (axis 1) F = F := by
    unfold F
    rw [component_reflect hμ hcf,← hf.mirror _ _ (radius_axis _),h₁]
  have hz := (reflect hμ (axis 1)).inner_map_map F u
  rw [hF,hs.second,inner_neg_right] at hz
  rw [← component_self hcf.1 hu,← component_inner,projection_constant hcf hf hn he]
  change ⟪F,u⟫ = 0
  linarith only [hz]

theorem placed_orthogonal (hf : PairFrame hμ hcf.1 D) (hn : ¬ Visible hcf.1 D)
    (he : radius e = 1) (hs : Sector hμ u) (hu : Mode hcf.1 3 u)
    (c : Point 2) {r : ℝ} (hr : 0 < r) :
    ⟪place hμ hcf.1 c (2*r) u.val,D.pairVector c e r⟫ = 0 := by
  have hz := record_orthogonal hcf hf hn he hs hu
  rw [← hf.scale c e r he hr] at hz
  have hz' := (real_inner_smul_left (shell hcf.1 (2*r) (shiftLp hμ (-c)
    (D.pairVector c e r))) u (r^(2*Δ))).symm.trans hz
  rw [shell_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,move_inner] at hz'
  have ht := (mul_eq_zero.mp hz').resolve_left (Real.rpow_pos_of_pos hr _).ne'
  rw [place_apply,← (shiftLp hμ (-c)).inner_map_map,shiftLp_add,neg_add_cancel,
    shiftLp_zero,real_inner_comm]
  exact ht

end StressTensor.Shear.Detect
