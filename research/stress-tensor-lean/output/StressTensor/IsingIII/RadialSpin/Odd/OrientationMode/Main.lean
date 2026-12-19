module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Main
public import StressTensor.IsingIII.RadialSpin.Odd.OrientationMode.Mirror
public import StressTensor.Separation.Level
import Mathlib.Tactic.Linarith

/-! A tensor transforming by a half-turn about each normal splits into
two conserved tensors of definite reflection sign. Their primarity
therefore implies primarity of the original tensor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial StressTensor.Separation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

private theorem split_divergence {d : ℝ} (u : Fin 3 → Space μ)
    (hm : ∀ i, Mode hcf.1 d (u i))
    (hd : (∑ i, descendant hμ hcf.1 d (axis i) (u i)) = 0) :
    (∑ i, descendant hμ hcf.1 d (axis i) (u i + invert hμ (u i))) = 0 ∧
    (∑ i, descendant hμ hcf.1 d (axis i) (u i - invert hμ (u i))) = 0 := by
  have hz : (∑ i, descendant hμ hcf.1 d (axis i) (invert hμ (u i))) = 0 := by
    have h := congrArg (invert hμ) hd
    simpa only [map_sum, map_zero, invert_descendant, Finset.sum_neg_distrib, neg_eq_zero] using h
  let v (i : Fin 3) : level hcf.1 d := ⟨u i, (mem_level_iff hμ hcf).mpr (hm i)⟩
  let w (i : Fin 3) : level hcf.1 d :=
    ⟨invert hμ (u i), (mem_level_iff hμ hcf).mpr ((hm i).invert_mode hμ)⟩
  constructor
  · have he (i : Fin 3) : descendant hμ hcf.1 d (axis i) (u i + invert hμ (u i)) =
        descendant hμ hcf.1 d (axis i) (u i) +
          descendant hμ hcf.1 d (axis i) (invert hμ (u i)) :=
      map_add (lineDerivative hμ hcf d (axis i)) (v i) (w i)
    simp only [he, Finset.sum_add_distrib, hd, hz, add_zero]
  have he (i : Fin 3) : descendant hμ hcf.1 d (axis i) (u i - invert hμ (u i)) =
      descendant hμ hcf.1 d (axis i) (u i) -
        descendant hμ hcf.1 d (axis i) (invert hμ (u i)) :=
    map_sub (lineDerivative hμ hcf d (axis i)) (v i) (w i)
  simp only [he, Finset.sum_sub_distrib, hd, hz, sub_zero]

theorem primary_of_inverted_conserved (W : Tensor →ₗ[ℝ] Space μ)
    (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (hm : ∀ A, Mode hcf.1 3 (W A))
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = invert hμ (reflect hμ w (W A)))
    (hd : ∀ j, (∑ i, descendant hμ hcf.1 3 (axis i) (W (Matrix.single i j 1))) = 0)
    (A : Tensor) : UniqueCFT.Radial.Primary hμ hcf.1 3 (W A) := by
  have hsplit (j : Fin 3) := split_divergence hμ hcf
    (fun i => W (Matrix.single i j 1)) (fun i => hm _) (hd j)
  have hp : UniqueCFT.Radial.Primary hμ hcf.1 3 (W A + invert hμ (W A)) := by
    refine primary_of_conserved hμ hcf (W + (invert hμ).toLinearMap.comp W)
      (ε := 1) (.inl rfl) ?_ ?_ ?_ (signed_mirror_add hμ W hr) (fun j => (hsplit j).1) A
    · intro B
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hs]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, ht, map_zero, add_zero]
    intro B
    change Mode hcf.1 3 (W B + invert hμ (W B))
    intro t ht'
    rw [map_add, hm B t ht', (hm B).invert_mode hμ t ht', smul_add]
  have hn : UniqueCFT.Radial.Primary hμ hcf.1 3 (W A - invert hμ (W A)) := by
    refine primary_of_conserved hμ hcf (W - (invert hμ).toLinearMap.comp W)
      (ε := -1) (.inr rfl) ?_ ?_ ?_ (signed_mirror_sub hμ W hr) (fun j => (hsplit j).2) A
    · intro B
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hs]
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, ht, map_zero, sub_zero]
    intro B
    change Mode hcf.1 3 (W B - invert hμ (W B))
    intro t ht'
    rw [map_sub, hm B t ht', (hm B).invert_mode hμ t ht', smul_sub]
  refine ⟨hm A, ?_⟩
  intro v hv z
  have ha := hp.orthogonal v hv z
  have hb := hn.orthogonal v hv z
  rw [inner_add_left] at ha
  rw [inner_sub_left] at hb
  linarith only [ha, hb]

end StressTensor.IsingIII.RadialSpin.Odd
end
