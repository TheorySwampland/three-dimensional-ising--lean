module

public import UniqueCFT.Conformal.Radial.DifferenceLine
public import UniqueCFT.Conformal.Radial.Resolved
import Mathlib.Tactic.Linarith

/-! The finite-difference identity extends to arbitrary inserted
sphere vectors by the compact spectral theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Difference

open QFTInfra.Foundation Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {u : Space μ} {v : Point 2} {k : ℕ}

def operator (r : ℝ) (v : Point 2) (k : ℕ) : Space μ →L[ℝ] Space μ :=
  step (fun s : ℝ => transmit hμ hs (s • v) r) k 0

theorem operator_apply (r : ℝ) (v : Point 2) (k : ℕ) (w : Space μ) :
    operator hμ hs r v k w = step (fun s : ℝ => transmit hμ hs (s • v) r w) k 0 := by
  have hh (n : ℕ) (t : ℝ) : step (fun s : ℝ => transmit hμ hs (s • v) r) n t w =
      step (fun s : ℝ => transmit hμ hs (s • v) r w) n t := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih => simp only [step,sub_apply,ih]
  exact hh k 0

theorem operator_mode (hu : Mode hcf.1 d u) (hr : 0 < r) (hk : d < (k:ℝ))
    (hi : ∀ t ∈ Icc (0:ℝ) k, r + radius (t • v) ≤ 1) {e : ℝ}
    {w : Space μ} (hw : Mode hcf.1 e w) :
    ⟪u,operator hμ hcf.1 r v k w⟫ = 0 := by
  rcases lt_or_ge e 0 with he|he
  · rw [negative_level hμ hcf he ((mem_level_iff hμ hcf).mpr hw),map_zero,inner_zero_right]
  have he' : d < e+(k:ℝ) := by linarith
  have hf : ∀ t ∈ Icc (0:ℝ) (0+k), radius (t • v) < 1 := by
    rw [zero_add]
    exact fun t ht => by linarith only [hi t ht,hr]
  have hg : step (fun s : ℝ => ⟪u,transmit hμ hcf.1 (s • v) r w⟫) k 0 =
      step (fun s : ℝ => r^e * ⟪u,fieldAt hμ hcf.1 e w (s • v)⟫) k 0 := by
    apply congr
    rw [zero_add]
    intro s hst
    have h : transmit hμ hcf.1 (s • v) r w = r^e • fieldAt hμ hcf.1 e w (s • v) := by
      rw [fieldAt_eq hμ hcf hw hr (hi s hst),smul_inv_smul₀ (Real.rpow_pos_of_pos hr e).ne']
    rw [h]
    exact real_inner_smul_right u (fieldAt hμ hcf.1 e w (s • v)) (r^e)
  rw [operator_apply]
  refine (map (innerSL ℝ u).toLinearMap
    (fun s : ℝ => transmit hμ hcf.1 (s • v) r w) k 0).trans ?_
  refine hg.trans ?_
  rw [scale,pairing hμ hcf hu hw he' hf,mul_zero]

theorem operator_pair (hu : Mode hcf.1 d u) (hr : 0 < r) (hk : d < (k:ℝ))
    (hi : ∀ t ∈ Icc (0:ℝ) k, r + radius (t • v) ≤ 1) (w : Space μ) :
    ⟪u,operator hμ hcf.1 r v k w⟫ = 0 := by
  have h : (innerSL ℝ u).comp (operator hμ hcf.1 r v k) = 0 :=
    mode_ext hμ hcf (fun _ _ hw => operator_mode hμ hcf hu hr hk hi hw)
  exact DFunLike.congr_fun h w

theorem operator_zero (hr : 0 < r) (hk : d < (k:ℝ))
    (hi : ∀ t ∈ Icc (0:ℝ) k, r + radius (t • v) ≤ 1) (w : Space μ) :
    component hcf.1 d (operator hμ hcf.1 r v k w) = 0 := by
  let y := operator hμ hcf.1 r v k w
  have hu := component_mode hμ hcf d y
  have hh := operator_pair hμ hcf hu hr hk hi w
  change ⟪component hcf.1 d y,y⟫ = 0 at hh
  have h := component_inner hcf.1 d (component hcf.1 d y) y
  rw [component_self hcf.1 hu,hh,real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)

end UniqueCFT.Radial.Difference
end
