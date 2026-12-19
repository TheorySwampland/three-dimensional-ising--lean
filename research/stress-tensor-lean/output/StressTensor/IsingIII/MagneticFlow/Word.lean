module

public import UniqueCFT.Conformal.Domain.WordSmooth
public import UniqueCFT.Field.GNS.Derivative

/-! # Differentiating arbitrary magnetic words in the physical Hilbert space -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT
open scoped InnerProductSpace Topology ComplexConjugate

variable {n : ℕ}

/-- Continuity at the base point extracted from a Schwartz difference
quotient. The punctured filter suffices for all the untouched letters. -/
theorem letter_limit (u : ℝ → RealTest) {v : RealTest} {s : ℝ}
    (hd : Tendsto (fun t => (t-s)⁻¹ • (u t - u s)) (𝓝[≠] s) (𝓝 v)) :
    Tendsto u (𝓝[≠] s) (𝓝 (u s)) := by
  have ht : Tendsto (fun t : ℝ => t-s) (𝓝[≠] s) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' s 0 (sub_self s) |>.mono_left nhdsWithin_le_nhds
  have he := (ht.smul hd).add_const (u s)
  rw [zero_smul, zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ s)
  rw [smul_inv_smul₀ (sub_ne_zero.mpr ht), sub_add_cancel]

/-- A strong derivative for a magnetic word with separately varying
letters. The derivative is a sum of words with exactly one replacement. -/
theorem word_derivative (R : WightmanFamily 2) (F : ℝ → Fin n → RealTest)
    (d : Fin n → RealTest) (s : ℝ)
    (hd : ∀ i, Tendsto (fun t => (t-s)⁻¹ • (F t i - F s i)) (𝓝[≠] s) (𝓝 (d i))) :
    HasDerivAt (fun t => GNS.vector R (List.ofFn (F t)))
      (∑ i, GNS.vector R (List.ofFn (Function.update (F s) i (d i)))) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  rw [show _root_.slope (fun t => GNS.vector R (List.ofFn (F t))) s =
      (fun t => (t-s)⁻¹ • (GNS.vector R (List.ofFn (F t)) - GNS.vector R (List.ofFn (F s))))
    from funext (slope_def_module _ _)]
  simp only [GNS.vector_difference]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine ((GNS.continuous_vector_ofFn R).tendsto _).comp ?_
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases he : j = i
  · subst j
    simp only [Function.update_self]
    exact hd i
  simp only [Function.update_of_ne he, GNS.replacePrefix]
  split
  · exact letter_limit (fun t => F t j) (hd j)
  · exact tendsto_const_nhds

end StressTensor.IsingIII.MagneticFlow
