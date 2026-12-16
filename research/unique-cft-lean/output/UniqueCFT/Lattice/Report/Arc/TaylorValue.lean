module

public import UniqueCFT.Lattice.Report.Arc.TaylorCompose
public import UniqueCFT.Lattice.Report.Arc.TaylorStep
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Tensor-valued Taylor evaluation of a real analytic germ. The
definition needs no topology on the coefficient algebra. All its real
coordinates are determined by scalar Taylor evaluations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct Filter
open scoped TensorProduct Classical Topology

variable {A E F G : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : Base A) (q : A ⊗[ℝ] E)

theorem tensor_ext {u v : A ⊗[ℝ] F}
    (h : ∀ (l : A →ₗ[ℝ] ℝ) (L : F →L[ℝ] ℝ), L (coefficient l u) = L (coefficient l v)) :
    u = v := by
  apply sub_eq_zero.mp
  apply coefficient_ext
  intro l
  rw [map_sub,sub_eq_zero]
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr (h l)

namespace Jet

def vector (f : E → F) (n : ℕ) : A ⊗[ℝ] F :=
  ∑ r : Fin n → Slots A, ((n.factorial:ℝ)⁻¹ • ∏ k, infinitesimal b (r k)) ⊗ₜ[ℝ]
    (iteratedFDeriv ℝ n f (coefficient b.residue.toLinearMap q)
      (fun k => directions q (r k)))

@[simp] theorem vector_zero (f : E → F) :
    vector b q f 0 = 1 ⊗ₜ[ℝ] f (coefficient b.residue.toLinearMap q) := by
  simp [vector,iteratedFDeriv_zero_apply]

theorem vector_read [CompleteSpace F] {f : E → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (l : A →ₗ[ℝ] ℝ) (L : F →L[ℝ] ℝ) (n : ℕ) :
    L (coefficient l (vector b q f n)) = l (coeff b q (L ∘ f) n) := by
  rw [vector,coeff,L.iteratedFDeriv_comp_left (show ContDiffAt ℝ n f _ from hf.contDiffAt)
    (i := n) le_rfl]
  simp only [map_sum,coefficient_tmul,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = L (iteratedFDeriv ℝ n f _ _) / _ * _
  rw [div_eq_inv_mul,mul_right_comm]

end Jet

def taylorValue (f : E → F) : A ⊗[ℝ] F :=
  ∑ n ∈ Finset.range b.order, Jet.vector b q f n

theorem taylorValue_read [CompleteSpace F] {f : E → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (l : A →ₗ[ℝ] ℝ) (L : F →L[ℝ] ℝ) :
    L (coefficient l (taylorValue b q f)) = l (taylor b q (L ∘ f)) := by
  simp only [taylorValue,Jet.expansion,map_sum,Jet.vector_read b q hf]

theorem taylorValue_residue (f : E → F) :
    coefficient b.residue.toLinearMap (taylorValue b q f) =
      f (coefficient b.residue.toLinearMap q) := by
  rw [taylorValue,map_sum,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Resampling.positive_order b)),Jet.vector_zero,coefficient_tmul]
  · simp
  intro n _ hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    simp only [Jet.vector,map_sum,coefficient_tmul,AlgHom.toLinearMap_apply,map_smul,
      map_prod,residue_infinitesimal]
    simp

theorem taylorValue_congr {f g : E → F}
    (h : f =ᶠ[𝓝 (coefficient b.residue.toLinearMap q)] g) :
    taylorValue b q f = taylorValue b q g := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Jet.vector,Jet.vector,(h.iteratedFDeriv ℝ n).eq_of_nhds]

theorem taylorValue_linear [CompleteSpace F] {f : E → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) (L : F →L[ℝ] G) :
    taylorValue b q (L ∘ f) = L.toLinearMap.baseChange A (taylorValue b q f) := by
  rw [taylorValue,taylorValue,map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Jet.vector,Jet.vector,map_sum,
    L.iteratedFDeriv_comp_left (show ContDiffAt ℝ n f _ from hf.contDiffAt) (i := n) le_rfl]
  exact Finset.sum_congr rfl fun _ _ => rfl

end UniqueCFT.Report.Arc
end
