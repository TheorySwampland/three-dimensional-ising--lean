module

public import StressTensor.IsingIII.Collision.Even.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Pull back the directional contraction through a linear argument
and an arbitrary normalization, using equality only near the evaluation point. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.EvenOrder

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem local_composition {m : ℕ} (L : E →L[ℝ] V) {g : V → ℝ} {x : E}
    (hg : ContDiffAt ℝ m g (L x)) :
    iteratedFDeriv ℝ m (g ∘ L) x =
      (iteratedFDeriv ℝ m g (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨s, hs, hg'⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨u, hus, hu, hu'⟩ := mem_nhds_iff.mp hs
  have ht := hu.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hg'.mono hus) hu.uniqueDiffOn
    ht.uniqueDiffOn hu' (i := m) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen _ ht (show x ∈ L ⁻¹' u from hu'),
    iteratedFDerivWithin_of_isOpen _ hu hu'] at he

/-- Each argument of the contraction acquires the same scalar r, for
example -1 for differentiation in the second slot of a difference. -/
theorem jet_pullback (m : ℕ) {f : E → ℝ} {g : V → ℝ} (L : E →L[ℝ] V)
    {x : E} {b : Fin 3 → E} {v : Fin 3 → V} (z : Fin 3 → ℂ) {c r : ℝ}
    (hg : ContDiffAt ℝ m g (L x)) (he : f =ᶠ[𝓝 x] fun y => c * g (L y))
    (hb : ∀ i, L (b i) = r • v i) :
    jet m f b z x = (c : ℂ) * (r : ℂ) ^ m * jet m g v z (L x) := by
  have hf := (he.iteratedFDeriv ℝ m).eq_of_nhds
  change iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m (fun y => c • (g ∘ L) y) x at hf
  rw [iteratedFDeriv_const_smul_apply' (hg.comp x L.contDiff.contDiffAt),
    local_composition L hg] at hf
  unfold jet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [hf, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, hb]
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => r) (fun i => v (I i)), Fin.prod_const]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end StressTensor.IsingIII.Collision.EvenOrder
end
