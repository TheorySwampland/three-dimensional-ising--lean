module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-! For changing finite tables, summability of the total variation in
the radius gives a single summable majorant and termwise convergence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TableVariation

open Filter
open scoped Topology Classical

variable {I : Type} {g : ℕ → I → ℝ} {f : I → ℝ}

theorem variation (h₀ : Summable (g 0))
    (hs : Summable (fun z : ℕ × I => |g (z.1+1) z.2 - g z.1 z.2|))
    (ht : ∀ i, Tendsto (fun j => g j i) atTop (𝓝 (f i))) :
    Summable f ∧ Tendsto (fun j => ∑' i, g j i) atTop (𝓝 (∑' i, f i)) := by
  let d := fun z : I × ℕ => |g (z.2+1) z.1 - g z.2 z.1|
  have hd : Summable d := hs.comp_injective (Equiv.prodComm I ℕ).injective
  obtain ⟨hi,hb⟩ := (summable_prod_of_nonneg (f := d) (fun _ => abs_nonneg _)).mp hd
  let B := fun i => ‖g 0 i‖ + ∑' j, d (i,j)
  have hB : Summable B := by simpa only [B,Real.norm_eq_abs] using h₀.abs.add hb
  have hm (j i) : ‖g j i‖ ≤ B i := by
    have hv : g 0 i + ∑ k ∈ Finset.range j, (g (k+1) i - g k i) = g j i := by
      rw [Finset.sum_range_sub (fun k => g k i),add_sub_cancel]
    refine (congrArg norm hv).symm.le.trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    rw [Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((hi i).sum_le_tsum (Finset.range j) (fun _ _ => abs_nonneg _))
  exact ⟨hB.of_norm_bounded (fun i => le_of_tendsto (ht i).norm (.of_forall fun j => hm j i)),
    tendsto_tsum_of_dominated_convergence hB ht (.of_forall hm)⟩

theorem finite [DecidableEq I] (S : ℕ → Finset I) (hS : Monotone S) (hc : ∀ i, ∀ᶠ j in atTop, i ∈ S j)
    (ht : ∀ i, Tendsto (fun j => g j i) atTop (𝓝 (f i)))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hb : ∀ᶠ j in atTop, ∀ i : I,
      ((S (j+1)).card:ℝ) *
      |(if i ∈ S (j+1) then g (j+1) i else 0) - (if i ∈ S j then g j i else 0)| ≤ q^j) :
    Summable f ∧ Tendsto (fun j => ∑ i ∈ S j, g j i) atTop (𝓝 (∑' i, f i)) := by
  let v := fun j i => if i ∈ S j then g j i else 0
  let d := fun z : ℕ × I => |v (z.1+1) z.2 - v z.1 z.2|
  have h₀ : Summable (v 0) := summable_of_ne_finset_zero (s := S 0) fun _ hi => ite_eq_right hi
  have hu (i) : Tendsto (fun j => v j i) atTop (𝓝 (f i)) :=
    (ht i).congr' ((hc i).mono fun _ hi => (ite_eq_left hi).symm)
  have hz (j i) (hi : i ∉ S (j+1)) : d (j,i) = 0 := by
    have hi' : i ∉ S j := fun h => hi (hS (Nat.le_succ _) h)
    simp [d,v,hi,hi']
  have hs : Summable d := by
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun j => summable_of_ne_finset_zero (s := S (j+1)) (hz j),?_⟩
    refine (summable_geometric_of_lt_one hq hq').of_norm_bounded_eventually_nat ?_
    filter_upwards [hb] with j hj
    rw [tsum_eq_sum (hz j),Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
    by_cases h : (S (j+1)).Nonempty
    · obtain ⟨i,hi,hh⟩ := Finset.exists_max_image (S (j+1)) (fun i => d (j,i)) h
      refine (Finset.sum_le_sum (fun k hk => hh k hk)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact hj i
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
      exact pow_nonneg hq _
  obtain ⟨hf,h⟩ := variation h₀ hs hu
  refine ⟨hf,h.congr fun j => ?_⟩
  rw [tsum_eq_sum (s := S j) (fun _ hi => ite_eq_right hi)]
  exact Finset.sum_congr rfl fun _ hi => ite_eq_left hi

end UniqueCFT.TableVariation
end
