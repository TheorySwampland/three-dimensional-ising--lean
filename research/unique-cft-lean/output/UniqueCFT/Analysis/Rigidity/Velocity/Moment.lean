module

public import UniqueCFT.Analysis.Rigidity.Velocity.Compression
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Ring

/-! Sparse representatives of all local affine tests. Besides the
value and the first differential, the representative preserves the
sum of the operator norms that occurs in the affine approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Probe (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →ₗ[ℝ] E) × E

private def affineMoment (x : E) (g : E →L[ℝ] ℝ) : Probe E →ₗ[ℝ] ℝ where
  toFun A := g (A.1 x + A.2)
  map_add' A B := by
    change g (A.1 x + B.1 x + (A.2 + B.2)) = _
    rw [add_add_add_comm,map_add]
  map_smul' r A := by
    change g (r • A.1 x + r • A.2) = r • g (A.1 x + A.2)
    rw [← smul_add,map_smul]

variable [FiniteDimensional ℝ E] {ι : Type*} {s : Finset ι} {w : ι → ℝ}

theorem compress_affine (p : ι → E) (g : ι → E →L[ℝ] ℝ) (f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ m ≤ (Module.finrank ℝ E)^2 + Module.finrank ℝ E + 3,
      ∃ (j : Fin m → ι) (u : Fin m → ℝ),
      (∀ k, j k ∈ s) ∧ (∀ k, 0 < u k) ∧ (∑ k, u k) = (∑ i ∈ s, w i) ∧
      (∑ k, u k * f (j k)) = (∑ i ∈ s, w i * f i) ∧
      (∑ k, u k * ‖g (j k)‖) = (∑ i ∈ s, w i * ‖g i‖) ∧
      ∀ (A : E →ₗ[ℝ] E) (v : E),
        (∑ k, u k * g (j k) (A (p (j k)) + v)) = ∑ i ∈ s, w i * g i (A (p i) + v) := by
  let z := fun i => (f i,‖g i‖,affineMoment (p i) (g i))
  obtain ⟨m,hm,j,u,hj,hu,hs,he⟩ := compress z hw
  refine ⟨m,hm.trans_eq ?_,j,u,hj,hu,hs,?_,?_,?_⟩
  · simp only [Probe,Module.finrank_prod,Module.finrank_linearMap,Module.finrank_self]
    ring
  · simpa only [z,Prod.fst_sum,Prod.smul_fst,smul_eq_mul] using congrArg Prod.fst he
  · simpa only [z,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,smul_eq_mul] using
      congrArg (fun y => y.2.1) he
  intro A v
  simpa only [z,Prod.snd_sum,Prod.smul_snd,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,affineMoment,LinearMap.coe_mk,AddHom.coe_mk] using
    congrArg (fun y => y.2.2 (A,v)) he

end UniqueCFT.Rigidity.Velocity
end
