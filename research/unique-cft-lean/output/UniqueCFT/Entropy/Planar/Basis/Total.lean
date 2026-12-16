module

public import UniqueCFT.Entropy.Planar.Basis.Columns
public import UniqueCFT.Entropy.Planar.Basis.Projection

/-!
# Completeness of an increasing family of finite columns

The strong limit of the finite blocks fixes every prescribed column
yᵢ Q. If those columns detect the zero left multiplier, this projection
is the identity. The resulting matrix units act on the original space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Basis

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : Op H} {S : VonNeumannAlgebra H} {y v : ℕ → Op H}

theorem block_mono (hcol : ∀ n, Columns Q S (Finset.range n) v)
    (i j : ℕ) (h : i ≤ j) :
    block (Finset.range j) v * block (Finset.range i) v = block (Finset.range i) v := by
  change block (Finset.range j) v * (∑ k ∈ Finset.range i, v k * star (v k)) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => by
    rw [← mul_assoc, (hcol j).block_mul (Finset.range_mono h hk)]

theorem total_of_columns
    (hy : ∀ x : Op H, x ∈ S → (∀ i, x * y i * Q = 0) → x = 0)
    (hcol : ∀ n, Columns Q S (Finset.range n) v)
    (hcover : ∀ i, block (Finset.range (i+2)) v * (y i * Q) = y i * Q) (x : H) :
    Tendsto (fun n => block (Finset.range n) v x) atTop (𝓝 x) := by
  obtain ⟨a, ha, ht⟩ := exists_projection_limit (fun n => (hcol n).block_mem)
    (fun n => (hcol n).block_projection) (block_mono hcol)
  have hfix (i : ℕ) : a * (y i * Q) = y i * Q := by
    apply ContinuousLinearMap.ext
    intro z
    refine tendsto_nhds_unique_of_eventuallyEq (ht ((y i * Q) z)) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop (i+2)] with n hn
    have he : block (Finset.range n) v * (y i * Q) = y i * Q := by
      calc
        _ = block (Finset.range n) v * (block (Finset.range (i+2)) v * (y i * Q)) :=
          congrArg (_ * ·) (hcover i).symm
        _ = _ := by rw [← mul_assoc, block_mono hcol _ _ hn, hcover]
    exact DFunLike.congr_fun he z
  have he : a - 1 = 0 := by
    apply hy _ (sub_mem ha (one_mem S))
    intro i
    rw [mul_assoc, sub_mul, hfix, one_mul, sub_self]
  rw [sub_eq_zero.mp he] at ht
  exact ht x

theorem units_of_columns (hq : IsStarProjection Q)
    (hy : ∀ x : Op H, x ∈ S → (∀ i, x * y i * Q = 0) → x = 0)
    (hcol : ∀ n, Columns Q S (Finset.range n) v)
    (hzero : v 0 = Q)
    (hcover : ∀ i, block (Finset.range (i+2)) v * (y i * Q) = y i * Q) :
    ∃ u : CountableUnits S, u.e 0 0 = Q := by
  have hm (i : ℕ) := (hcol (i+1)).mem i (Finset.self_mem_range_succ i)
  have hp (i : ℕ) := (hcol (i+1)).support i (Finset.self_mem_range_succ i)
  have hpair (j k : ℕ) : star (v j) * v k = if j = k then Q else 0 :=
    (hcol (j+k+1)).pair j (Finset.mem_range.mpr (by omega)) k (Finset.mem_range.mpr (by omega))
  refine ⟨{
    e i j := v i * star (v j)
    mem i j := mul_mem (hm i) (star_mem (hm j))
    star_unit i j := by rw [star_mul, star_star]
    mul_unit i j k l := ?_
    total := total_of_columns hy hcol hcover }, ?_⟩
  · rw [mul_assoc (v i), ← mul_assoc (star (v j)), hpair]
    split
    · rw [← mul_assoc, hp]
    · rw [zero_mul, mul_zero]
  · change v 0 * star (v 0) = Q
    rw [hzero, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]

end UniqueCFT.Entropy.Planar.Basis

end
