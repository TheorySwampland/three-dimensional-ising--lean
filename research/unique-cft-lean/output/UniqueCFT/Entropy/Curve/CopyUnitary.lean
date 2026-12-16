module

public import UniqueCFT.Entropy.Curve.CopyEmbed
import Mathlib.Logic.Equiv.Basic

/-! The unitary writes the outcome onto an initially pure register.
On the range of projection k it exchanges coordinates zero and k. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.RecordChart

open Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : VonNeumannAlgebra H} {n : ℕ} [NeZero n] (e : RecordChart E n)

def control : Space (Fin n) H →L[ℂ] Space (Fin n) H :=
  blocks fun i j => ∑ k, if Equiv.swap 0 k i = j then e.p k else 0

theorem control_mem : e.control ∈ ampli (Fin n) E := by
  apply blocks_mem
  intro i j
  refine sum_mem fun k _ => ?_
  split
  · exact e.mem k
  exact zero_mem _

theorem control_star : star e.control = e.control := by
  apply entry_ext
  intro i j
  rw [entry_star,control,entry_blocks,entry_blocks,star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : Equiv.swap 0 k j = i ↔ Equiv.swap 0 k i = j :=
    Equiv.swap_apply_eq_iff.trans eq_comm
  by_cases h : Equiv.swap 0 k i = j
  · rw [ite_eq_left (he.mpr h),ite_eq_left h,e.adjoint]
  rw [ite_eq_right (mt he.mp h),ite_eq_right h,star_zero]

theorem control_at (x : Space (Fin n) H) (i : Fin n) :
    e.control x i = ∑ k, e.p k (x (Equiv.swap 0 k i)) := by
  rw [control,blocks_apply]
  simp only [sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (Equiv.swap 0 k i)]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj.symm,zero_apply]
  · simp

theorem control_sq : e.control * e.control = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rw [mul_apply_eq_comp,e.control_at,one_apply_eq_self]
  calc
    _ = ∑ k, e.p k (x i) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e.control_at,map_sum,Finset.sum_eq_single k]
      · rw [←mul_apply_eq_comp,e.mul,ite_eq_left rfl,Equiv.swap_apply_self]
      · intro j _ hj
        rw [←mul_apply_eq_comp,e.mul,ite_eq_right hj.symm,zero_apply]
      · simp
    _ = _ := by rw [←sum_apply,e.total,one_apply_eq_self]

theorem control_put (Ω : H) : e.control (put 0 Ω) = e.embed Ω := by
  apply PiLp.ext
  intro i
  rw [e.control_at,e.embed_at,Finset.sum_eq_single i]
  · rw [put_apply,Equiv.swap_apply_right,ite_eq_left rfl]
  · intro k _ hk
    have hn : Equiv.swap 0 k i ≠ 0 := by
      rw [Ne,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]
      exact hk.symm
    rw [put_apply,ite_eq_right hn,map_zero]
  · simp

theorem copy_unitary :
    ∃ U : Space (Fin n) H →L[ℂ] Space (Fin n) H, star U = U ∧ U * U = 1 ∧
      U ∈ ampli (Fin n) E ∧ ∀ Ω, U (put (0:Fin n) Ω) = e.embed Ω :=
  ⟨e.control,e.control_star,e.control_sq,e.control_mem,e.control_put⟩

end UniqueCFT.Entropy.PulseWord.Algebra.RecordChart
end
