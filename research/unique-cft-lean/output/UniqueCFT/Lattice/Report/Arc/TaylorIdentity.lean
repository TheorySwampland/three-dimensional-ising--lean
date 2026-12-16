module

public import UniqueCFT.Lattice.Report.Arc.TaylorAction
public import UniqueCFT.Lattice.Report.Arc.TaylorLinear

/-! Elementary identities and the augmentation filtration for vector
Taylor evaluation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct Filter
open scoped TensorProduct Classical Topology

variable {A E F : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Base A)

theorem linearAction_layer {k : ℕ} {u : A ⊗[ℝ] (E →L[ℝ] F)}
    (hu : u ∈ b.layer _ k) {v : A ⊗[ℝ] E} (hv : v ∈ b.layer _ 1) :
    linearAction u v ∈ b.layer _ (k+1) := by
  have hs : b.Small k (linearAction u) := by
    intro x
    let L : A ⊗[ℝ] (E →L[ℝ] F) →ₗ[A] A ⊗[ℝ] F :=
      (LinearMap.flip linearAction) x
    exact b.push L hu
  rw [Nat.add_comm k 1]
  exact hs.push hv

theorem residue_layer (v : A ⊗[ℝ] E) :
    v - 1 ⊗ₜ[ℝ] coefficient b.residue.toLinearMap v ∈ b.layer _ 1 := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    rw [coefficient_tmul,← smul_tmul,← sub_tmul,tmul_eq_smul_one_tmul,Base.layer,pow_one]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    change b.residue (a - b.residue a • (1 : A)) = 0
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]
  | add u v hu hv =>
    rw [map_add,tmul_add,add_sub_add_comm]
    exact (b.layer _ 1).add_mem hu hv

variable [FiniteDimensional ℝ A] (q : A ⊗[ℝ] E)

theorem taylorValue_const (c : F) : taylorValue b q (fun _ => c) = 1 ⊗ₜ[ℝ] c := by
  rw [taylorValue,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Resampling.positive_order b)),Jet.vector_zero]
  intro n _ hn
  rw [Jet.vector,iteratedFDeriv_const_of_ne hn]
  simp

theorem taylorValue_id [CompleteSpace E] : taylorValue b q id = q := by
  apply tensor_ext
  intro l L
  rw [taylorValue_read b q analyticAt_id,Function.comp_id,taylor_ev,linear_readout]

variable [CompleteSpace F] {f g : E → F}

theorem taylorValue_add (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient b.residue.toLinearMap q)) :
    taylorValue b q (fun x => f x + g x) = taylorValue b q f + taylorValue b q g := by
  change taylorValue b q (f+g) = _
  simp only [taylorValue,Jet.vector,iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt,
    add_apply,tmul_add,Finset.sum_add_distrib]

theorem taylorValue_sub (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient b.residue.toLinearMap q)) :
    taylorValue b q (fun x => f x - g x) = taylorValue b q f - taylorValue b q g := by
  change taylorValue b q (f-g) = _
  simp only [taylorValue,Jet.vector,iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt,
    sub_apply,tmul_sub,Finset.sum_sub_distrib]

end UniqueCFT.Report.Arc
end
