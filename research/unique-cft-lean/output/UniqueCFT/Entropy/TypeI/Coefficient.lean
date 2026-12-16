module

public import UniqueCFT.Entropy.TypeI.Units
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Repeated matrix coefficients

The coefficient in row i and column j is repeated on each diagonal
block. These operators commute with all matrix units. Conversely an
operator commuting with the units and all the repeated coefficients of
a bounded operator commutes with that operator.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Units

variable (u : Units H ι) {a b : H →L[ℂ] H}

def coefficient (a : H →L[ℂ] H) (i j : ι) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun x := ∑' k, u.e k i (a (u.e j k x))
      map_add' x y := by
        simp only [map_add]
        exact (u.summable a i j x).tsum_add (u.summable a i j y)
      map_smul' z x := by
        simp only [map_smul, RingHom.id_apply]
        exact tsum_const_smul'' z }
    ‖a‖ (fun x => le_of_tendsto_of_tendsto'
      (u.summable a i j x).hasSum.norm ((u.total x).norm.const_mul ‖a‖)
      (fun s => u.sum_le s a i j x))

theorem apply_coefficient (a : H →L[ℂ] H) (i j : ι) (x : H) :
    u.coefficient a i j x = ∑' k, u.e k i (a (u.e j k x)) := rfl

theorem unit_coefficient (a : H →L[ℂ] H) (i j k l : ι) :
    u.e k l * u.coefficient a i j = u.e k i * a * u.e j l := by
  ext x
  change u.e k l (u.coefficient a i j x) = u.e k i (a (u.e j l x))
  rw [u.apply_coefficient,(u.e k l).map_tsum (u.summable a i j x),tsum_eq_single l]
  · change (u.e k l * u.e l i) (a (u.e j l x)) = _
    rw [u.mul]
  intro m hm
  change (u.e k l * u.e m i) (a (u.e j m x)) = _
  rw [u.zero _ _ _ _ hm.symm]
  rfl

theorem coefficient_unit (a : H →L[ℂ] H) (i j k l : ι) :
    u.coefficient a i j * u.e k l = u.e k i * a * u.e j l := by
  ext x
  change u.coefficient a i j (u.e k l x) = u.e k i (a (u.e j l x))
  rw [u.apply_coefficient,tsum_eq_single k]
  · change u.e k i (a ((u.e j k * u.e k l) x)) = _
    rw [u.mul]
  intro m hm
  change u.e m i (a ((u.e j m * u.e k l) x)) = _
  rw [u.zero _ _ _ _ hm]
  simp

def Invariant (a : H →L[ℂ] H) : Prop := ∀ i j, Commute a (u.e i j)

theorem invariant (a : H →L[ℂ] H) (i j : ι) : u.Invariant (u.coefficient a i j) :=
  fun k l => (u.coefficient_unit a i j k l).trans (u.unit_coefficient a i j k l).symm

theorem commute_coefficient (ha : u.Invariant a) (hab : Commute a b) (i j : ι) :
    Commute a (u.coefficient b i j) := by
  apply ContinuousLinearMap.ext
  intro x
  change a (u.coefficient b i j x) = u.coefficient b i j (a x)
  rw [u.apply_coefficient,u.apply_coefficient,a.map_tsum (u.summable b i j x)]
  apply tsum_congr
  intro k
  exact DFunLike.congr_fun (((ha k i).mul_right hab).mul_right (ha j k)).eq x

theorem ext_left (h : ∀ i, u.e i i * a = u.e i i * b) : a = b := by
  ext x
  have he : (fun i => u.e i i (a x)) = fun i => u.e i i (b x) :=
    funext fun i => DFunLike.congr_fun (h i) x
  have ht := u.total (a x)
  rw [he] at ht
  exact ht.unique (u.total (b x))

theorem ext_right (h : ∀ i, a * u.e i i = b * u.e i i) : a = b := by
  ext x
  have he : (fun i => a (u.e i i x)) = fun i => b (u.e i i x) :=
    funext fun i => DFunLike.congr_fun (h i) x
  have ht := (u.total x).mapL a
  rw [he] at ht
  exact ht.unique ((u.total x).mapL b)

theorem commute_of_coefficient (ha : u.Invariant a)
    (h : ∀ i j, Commute a (u.coefficient b i j)) : Commute a b := by
  apply u.ext_left
  intro i
  apply u.ext_right
  intro j
  have hv := ((ha i j).mul_right (h i j)).eq
  rw [u.unit_coefficient] at hv
  rw [← mul_assoc, ← (ha i i).eq, mul_assoc a, mul_assoc a,
    hv]
  simp only [mul_assoc, (ha j j).eq]

end Units
end UniqueCFT.Entropy.TypeI
end
