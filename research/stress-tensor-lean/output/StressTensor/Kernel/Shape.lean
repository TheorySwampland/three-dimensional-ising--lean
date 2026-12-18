module

public import StressTensor.Kernel.Finite
public import StressTensor.Native.Shape
public import UniqueCFT.Lattice.Transfer.Realization
import Mathlib.Data.Matrix.Basis

/-! One subsequence works simultaneously for all exterior observations
and all tensor polarizations. Locality is a closed condition on each
scalar response. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer StressTensor.Native
open scoped Topology

variable {μ : FieldLaw}

private def assemble (p : Fin 3 × Fin 3 → Outer μ →L[ℝ] ℝ) :
    Tensor →ₗ[ℝ] (Outer μ →L[ℝ] ℝ) where
  toFun A := ∑ i, ∑ j, A i j • p (i, j)
  map_add' A B := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp only [Matrix.smul_apply, smul_eq_mul, mul_smul,
    RingHom.id_apply, Finset.smul_sum]

private theorem eval_decompose (E : ExteriorForm μ) (A : Tensor) (G : Outer μ) :
    E.eval A G = ∑ i, ∑ j, A i j * E.eval (Matrix.single i j 1) G := by
  have he (i j : Fin 3) : Matrix.single i j (A i j) =
      A i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have h := congrArg (fun B => E.eval B G) (Matrix.matrix_eq_sum_single A)
  simpa only [he, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    using h

theorem extract_exterior (E : ℕ → ExteriorForm μ)
    (hb : ∀ A, ∃ C : ℝ, ∀ᶠ j in atTop, ‖(E j).eval A‖ ≤ C) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ F : ExteriorForm μ,
      ∀ A G, Tendsto (fun j => (E (s j)).eval A G) atTop (𝓝 (F.eval A G)) := by
  have := field_separable μ
  let L := fun i : Fin 3 × Fin 3 => fun j => (E j).eval (Matrix.single i.1 i.2 1)
  obtain ⟨s, hs, ht⟩ := extract_finite L (fun _ => hb _) Finset.univ
  choose p hp using fun i => ht i (Finset.mem_univ i)
  have hv (A : Tensor) (G : Outer μ) :
      Tendsto (fun j => (E (s j)).eval A G) atTop (𝓝 (assemble p A G)) := by
    have he : assemble p A G = ∑ i, ∑ j, A i j * p (i, j) G := by
      change (∑ i, ∑ j, A i j • p (i, j)) G = _
      simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [he]
    simp only [eval_decompose _ A G]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hp (i, j) G).const_mul _
  refine ⟨s, hs, ⟨assemble p, ?_⟩, hv⟩
  intro A G hG
  exact tendsto_nhds_unique (hv A G) (tendsto_const_nhds.congr fun j =>
    ((E (s j)).localize A G hG).symm)

end StressTensor.Kernel
end
