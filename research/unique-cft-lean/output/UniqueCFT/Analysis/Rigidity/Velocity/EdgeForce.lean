module

public import UniqueCFT.Analysis.Rigidity.Velocity.EdgeEnergy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a constrained minimum of the weighted squared lengths, the
force at every vertex is an inward normal of its admissible set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Edge

open Set Finset Filter
open scoped RealInnerProductSpace Topology Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {S : ι → Set E} {p : ι → ι → ℝ} {w : ι → E}

def force (p : ι → ι → ℝ) (w : ι → E) (i : ι) :=
  ∑ j,p i j • (w i-w j)

theorem force_pair (hp : ∀ i j, p i j = p j i) (w u : ι → E) :
    (∑ i,∑ j,p i j*⟪w i-w j,u i-u j⟫) = 2*∑ i,⟪force p w i,u i⟫ := by
  simp only [inner_sub_right,mul_sub,sum_sub_distrib,force,sum_inner,real_inner_smul_left]
  have he : (∑ i,∑ j,p i j*⟪w i-w j,u j⟫) = -(∑ i,∑ j,p i j*⟪w i-w j,u i⟫) := by
    rw [sum_comm,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [hp j i,← neg_sub (w i) (w j),inner_neg_left,mul_neg]
  rw [he,sub_neg_eq_add,two_mul]

theorem energy_shift (hp : ∀ i j,p i j = p j i) (w u : ι → E) (t : ℝ) :
    energy p (w + t • u) = energy p w + t*(4*(∑ i,⟪force p w i,u i⟫)+t*energy p u) := by
  rw [show 4*(∑ i,⟪force p w i,u i⟫) = 2*(∑ i,∑ j,p i j*⟪w i-w j,u i-u j⟫) by
    rw [force_pair hp]; ring]
  simp only [energy,mul_add,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub,
    norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem energy_minimum (hp : ∀ i j,p i j = p j i) (hs : ∀ i,Convex ℝ (S i))
    (hw : ∀ i,w i ∈ S i) (hm : ∀ z : ι → E,(∀ i,z i ∈ S i) → energy p w ≤ energy p z)
    (z : ι → E) (hz : ∀ i,z i ∈ S i) :
    0 ≤ ∑ i,⟪force p w i,z i-w i⟫ := by
  let a := ∑ i,⟪force p w i,z i-w i⟫
  let b := energy p (z-w)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ 4*a+t*b := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with t ht
    have hu (i) : (w+t • (z-w)) i ∈ S i := by
      rw [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,show w i+t • (z i-w i) =
        (1-t) • w i+t • z i by module]
      exact hs i (hw i) (hz i) (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel _ _)
    have hh := hm _ hu
    rw [energy_shift hp,le_add_iff_nonneg_right] at hh
    exact nonneg_of_mul_nonneg_right hh ht.1
  have ht : Tendsto (fun t : ℝ => 4*a+t*b) (𝓝[>] 0) (𝓝 (4*a+0*b)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
  have hq := ge_of_tendsto ht he
  change 0 ≤ a
  linarith only [hq]

theorem normal (hp : ∀ i j,p i j = p j i) (hs : ∀ i,Convex ℝ (S i))
    (hw : ∀ i,w i ∈ S i) (hm : ∀ z : ι → E,(∀ i,z i ∈ S i) → energy p w ≤ energy p z)
    (i : ι) (u : E) (hu : u ∈ S i) :
    0 ≤ ⟪force p w i,u-w i⟫ := by
  have hz (j) : Function.update w i u j ∈ S j := by
    by_cases hj : j = i
    · simpa [hj] using hu
    simpa [hj] using hw j
  have ht := energy_minimum hp hs hw hm _ hz
  rw [sum_eq_single i] at ht
  · simpa using ht
  · intro j _ hj
    simp [hj]
  simp

end UniqueCFT.Rigidity.Velocity.Edge
end
