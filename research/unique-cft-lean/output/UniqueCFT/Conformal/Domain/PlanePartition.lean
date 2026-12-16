module

public import UniqueCFT.Conformal.Domain.TraceMajorant
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth decomposition in spatial dimension two. Each added patch
takes its share of the remaining weight, so no reciprocal of the bump
sum is needed. The number of patches costs only the inverse area. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Metric Set
open scoped ContDiff

variable {t B L : ℝ} {ι : Type*}

def patch (ht : 0 < t) (p : Place) : ContDiffBump p :=
  ⟨t/2,t,half_pos ht,half_lt_self ht⟩

private def residual (ht : 0 < t) (p : ι → Place) (S : Finset ι) (x : Place) :=
  ∏ i ∈ S, (1 - patch ht (p i) x)

private theorem residual_smooth (ht : 0 < t) (p : ι → Place) (S : Finset ι) :
    ContDiff ℝ ∞ (residual ht p S) :=
  contDiff_prod (f := fun i x => 1 - patch ht (p i) x)
    fun _ _ => contDiff_const.sub (ContDiffBump.contDiff _)

private theorem residual_bounds (ht : 0 < t) (p : ι → Place) (S : Finset ι) (x : Place) :
    0 ≤ residual ht p S x ∧ residual ht p S x ≤ 1 := by
  have hn (i : ι) (_ : i ∈ S) : 0 ≤ 1 - patch ht (p i) x :=
    sub_nonneg.mpr (ContDiffBump.le_one _)
  refine ⟨Finset.prod_nonneg hn, ?_⟩
  simpa only [residual, Finset.prod_const_one] using
    (Finset.prod_le_prod₀ hn fun _ _ => sub_le_self (1 : ℝ) (ContDiffBump.nonneg _))

private theorem take_patch (ht : 0 < t) (p : ι → Place) (S : Finset ι)
    (u : trials) (hu : ∀ x, |u.val x| ≤ B) :
    ∃ v : ι → trials, (∀ i ∈ S, Placed (v i) (p i) t B) ∧
      ∀ x, ∑ i ∈ S, (v i).val x = (1-residual ht p S x) * u.val x := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => 0,by simp,by simp [residual]⟩
  | @insert i S hi ih =>
    obtain ⟨v,hv,he⟩ := ih
    let g : trials := ⟨fun x => patch ht (p i) x * residual ht p S x * u.val x,
      ((patch ht (p i)).contDiff.mul (residual_smooth ht p S)).mul u.property.1,
      u.property.2.mul_left⟩
    have hg : Placed g (p i) t B := by
      refine ⟨ht,fun x => ?_,fun x hx => ?_⟩
      · obtain ⟨hn,hb⟩ := residual_bounds ht p S x
        have hp : 0 ≤ patch ht (p i) x := (patch ht (p i)).nonneg
        have hh : patch ht (p i) x * residual ht p S x ≤ 1 :=
          (mul_le_of_le_one_right hp hb).trans (patch ht (p i)).le_one
        change |patch ht (p i) x * residual ht p S x * u.val x| ≤ B
        rw [abs_mul, abs_of_nonneg (mul_nonneg hp hn)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (hu x)
      · by_contra h
        have hd : t ≤ dist x (p i) := (not_le.mp (fun hz => h (mem_closedBall.mpr hz))).le
        have hz := (patch ht (p i)).zero_of_le_dist hd
        exact hx (by simp [g,hz])
    let w j := if j = i then g else v j
    have hw (j : ι) (hj : j ∈ S) : w j = v j := ite_eq_right (fun h : j = i => hi (h ▸ hj))
    refine ⟨w, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa [w] using hg
      · rw [hw _ h]
        exact hv _ h
    · intro x
      rw [Finset.sum_insert hi, Finset.sum_congr rfl
        (show ∀ j ∈ S, (w j).val x = (v j).val x from fun _ hj => by rw [hw _ hj]), he x]
      simp only [w, ite_true, g, residual, Finset.prod_insert hi]
      ring

private def count (L t : ℝ) := ⌊2 * L / t⌋₊ + 1

private def centers (L t : ℝ) (i : Fin 2 → Fin (count L t)) : Place :=
  fun j => ((i j : ℝ) + 1/2) * t - L

private theorem cover (ht : 0 < t) {x : Place} (hx : ‖x‖ ≤ L) :
    ∃ i : Fin 2 → Fin (count L t), patch ht (centers L t i) x = 1 := by
  have hb (j : Fin 2) : -L ≤ x j ∧ x j ≤ L := abs_le.mp ((norm_le_pi_norm _ j).trans hx)
  let i (j : Fin 2) : Fin (count L t) :=
    ⟨⌊(x j + L) / t⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(hb j).2]) ht.le))⟩
  refine ⟨i,(patch ht _).one_of_mem_closedBall ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (half_pos ht).le).mpr
  intro j
  have hp : 0 ≤ (x j+L)/t := div_nonneg (by linarith [(hb j).1]) ht.le
  have hl := (le_div_iff₀ ht).mp (Nat.floor_le hp)
  have hu := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((x j + L)/t))
  rw [Real.norm_eq_abs]
  change |x j - (((⌊(x j + L)/t⌋₊ : ℝ) + 1/2) * t - L)| ≤ t / 2
  rw [abs_le]
  constructor <;> linarith

/-- A smooth finite decomposition into cells of radius t. -/
theorem partition (hL : 0 < L) (ht : 0 < t) (ht' : t ≤ 1) (u : trials)
    (hu : ∀ x, |u.val x| ≤ B) (hs : ∀ x, u.val x ≠ 0 → ‖x‖ ≤ L) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Place) (v : I → trials),
      (Fintype.card I : ℝ) * t^2 ≤ (2*L+1)^2 ∧
      (∀ i, Placed (v i) (p i) t B) ∧ u = ∑ i, v i := by
  classical
  let I := Fin 2 → Fin (count L t)
  obtain ⟨v,hv,he⟩ := take_patch ht (centers L t) Finset.univ u hu
  refine ⟨I,inferInstance,centers L t,v,?_,fun i => hv _ (Finset.mem_univ _),?_⟩
  · have hc : (count L t : ℝ) * t ≤ 2*L+1 := by
      have hh := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity : 0 ≤ 2*L/t))
      simp only [count,Nat.cast_add,Nat.cast_one]
      linarith
    rw [show Fintype.card I = count L t ^ 2 by simp [I], Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hc 2
  · apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply, he x]
    by_cases hx : u.val x = 0
    · rw [hx,mul_zero]
    obtain ⟨i,hi⟩ := cover ht (hs x hx)
    have hz : residual ht (centers L t) Finset.univ x = 0 := by
      unfold residual
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hi,sub_self]
    rw [hz, sub_zero, one_mul]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
