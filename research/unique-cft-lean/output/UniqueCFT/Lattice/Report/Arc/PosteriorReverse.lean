module

public import UniqueCFT.Lattice.Report.Arc.PosteriorRow
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! Reassemble the limits of the real coordinates of the posterior
into a single linear map over the augmented algebra. The limit
characterization is independent of the reconstruction basis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

def scalar (l : A →ₗ[ℝ] ℝ) :=
  Classical.epsilon (fun G => ∃ M : ℕ, Limit M (row w a q T l) G)

variable [FiniteDimensional ℝ A]

def assemble : ↥(localized Y) →ₗ[ℝ] A ⊗[ℝ] ↥(localized Y) :=
  let b := Module.finBasis ℝ A
  ∑ i, (TensorProduct.mk ℝ A ↥(localized Y) (b i)).comp (scalar w a q T (b.coord i))

def reverse : Module.End A (A ⊗[ℝ] ↥(localized Y)) :=
  (assemble w a q T).liftBaseChange A

theorem mul_apply (c : A) (f : ↥(localized Y)) (x : Site → Y) :
    let b := Module.finBasis ℝ A
    eval x (reverse w a q T (c ⊗ₜ[ℝ] f)) =
      ∑ i, (scalar w a q T (b.coord i) f).val x • (b i * c) := by
  simp only [reverse,assemble,LinearMap.liftBaseChange_tmul,map_smul,LinearMap.sum_apply,
    LinearMap.comp_apply,TensorProduct.mk_apply,map_sum,eval_tmul]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_eq_mul,mul_smul_comm,mul_comm]

namespace Solved

variable {w a q T} (h : Solved w a q T)
include h

omit [FiniteDimensional ℝ A] in
theorem scalar_limit (l : A →ₗ[ℝ] ℝ) :
    ∃ M : ℕ, Limit M (row w a q T l) (scalar w a q T l) := by
  obtain ⟨M,_,hs⟩ := h
  obtain ⟨G,hG⟩ := hs l
  exact Classical.epsilon_spec (p := fun G => ∃ k : ℕ, Limit k (row w a q T l) G) ⟨G,M,hG⟩

theorem limit_tmul (c : A) (f : ↥(localized Y)) (x e : Site → Y) (l : A →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (expect w a q T j x e (fun y => eval y (c ⊗ₜ[ℝ] f))))
      atTop (𝓝 (l (eval x (reverse w a q T (c ⊗ₜ[ℝ] f))))) := by
  let b := Module.finBasis ℝ A
  have ht (i) := ((h.scalar_limit (b.coord i)).choose_spec.limit f x e).mul_const (l (b i*c))
  rw [mul_apply,map_sum]
  simp only [map_smul,smul_eq_mul]
  refine (tendsto_finsetSum Finset.univ (fun i _ => ht i)).congr fun j => ?_
  let y := expect w a q T j x e (fun t => algebraMap ℝ A (f.val t))
  have he : expect w a q T j x e (fun v => eval v (c ⊗ₜ[ℝ] f)) = y*c := by
    rw [mul_comm y,show (fun v => eval v (c ⊗ₜ[ℝ] f)) =
      fun v => c * algebraMap ℝ A (f.val v) by
        funext v; rw [eval_tmul,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]]
    exact expect_mul w a q T j x e c _
  rw [he]
  have hu := congrArg (fun r : A => l (r*c)) (b.sum_repr y)
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul] at hu
  simp only [row_expect]
  exact hu

theorem limit (f : A ⊗[ℝ] ↥(localized Y)) (x e : Site → Y) (l : A →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (expect w a q T j x e (fun y => eval y f))) atTop
      (𝓝 (l (eval x (reverse w a q T f)))) := by
  induction f using TensorProduct.inductionOn with
  | tmul c f => exact h.limit_tmul c f x e l
  | add f g hf hg =>
    simp only [map_add,expect_add]
    exact hf.add hg

theorem row_limit (c : A) (f : ↥(localized Y)) (x e : Site → Y) (l : A →ₗ[ℝ] ℝ) :
    Tendsto (fun j => row w a q T (l.comp (LinearMap.mulRight ℝ c)) j x e f.val) atTop
      (𝓝 (l (eval x (reverse w a q T (c ⊗ₜ[ℝ] f))))) := by
  refine (h.limit_tmul c f x e l).congr fun j => ?_
  rw [row_expect,LinearMap.comp_apply,LinearMap.mulRight_apply,mul_comm _ c,←expect_mul]
  simp only [eval_tmul,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

theorem continuous : ContinuousRows (reverse w a q T) := by
  intro c l
  let L := l.comp (LinearMap.mulRight ℝ c)
  obtain ⟨_,hs⟩ := h.scalar_limit L
  have he : (fun f : ↥(localized Y) => coefficient l (reverse w a q T (c ⊗ₜ[ℝ] f))) =
      ⇑(scalar w a q T L) := by
    funext f
    refine Subtype.ext (funext fun x => ?_)
    rw [←eval_coefficient]
    exact tendsto_nhds_unique (h.row_limit c f x (fun _ => a) l)
      (hs.limit f x (fun _ => a))
  rw [he]
  exact hs.continuous

end Solved

end UniqueCFT.Report.Arc.Posterior
end

