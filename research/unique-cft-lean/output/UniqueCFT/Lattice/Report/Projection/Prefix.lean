module

public import UniqueCFT.Lattice.Report.Projection.Linear
public import UniqueCFT.Lattice.Report.Speed.Source
import Mathlib.Analysis.Normed.Group.Tannery
import NonzeroQFT.AtlasUpperCubeGeometry

/-!
# Successive changes of a reading in the fixed lattice order

The order need not be a well-order. The identity holds first on
configurations with finite support and then by absolute convergence.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D Filter
open Radial (ordinal Weight)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {A : Type} (a : A) (f : (Site → A) → ℝ) (j : Site) (x : Site → A)

def earlier (k : Site) : A := if ordinal k < ordinal j then x k else a

def orderedChange : ℝ := f (Function.update (earlier a j x) j (x j)) - f (earlier a j x)

theorem orderedChange_default (h : x j = a) : orderedChange a f j x = 0 := by
  have he : x j = earlier a j x j := by simp [earlier,h]
  rw [orderedChange,he,Function.update_eq_self,sub_self]

theorem orderedChange_finite (S : Finset Site) (hx : ∀ i ∉ S, x i = a) :
    ∑ j ∈ S, orderedChange a f j x = f x - f (fun _ => a) := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [Finset.sum_empty,show x = fun _ => a from funext fun i => hx i (by simp),sub_self]
    obtain ⟨i,hi,hm⟩ := S.exists_max_image ordinal hne
    have hp (k : Site) (hk : k ∉ S.erase i) : earlier a i x k = a := by
      by_cases h : k ∈ S
      · have he : k = i := by
          by_contra hn
          exact hk (Finset.mem_erase.mpr ⟨hn,h⟩)
        subst k
        exact ite_eq_right (lt_irrefl _)
      simp [earlier,hx k h]
    have hu : Function.update (earlier a i x) i (x i) = x := by
      funext k
      by_cases he : k = i
      · simp [he]
      rw [Function.update_of_ne he]
      by_cases hk : k ∈ S
      · exact ite_eq_left (lt_of_le_of_ne (hm k hk) (fun h => he (toLex.injective h)))
      simp [earlier,hx k hk]
    have he (j : Site) (hj : j ∈ S.erase i) :
        orderedChange a f j x = orderedChange a f j (earlier a i x) := by
      obtain ⟨hj',hj⟩ := Finset.mem_erase.mp hj
      have ht := lt_of_le_of_ne (hm j hj) (fun h => hj' (toLex.injective h))
      have h₁ : earlier a j (earlier a i x) = earlier a j x := by
        funext k
        by_cases hk : ordinal k < ordinal j
        · unfold earlier
          rw [ite_eq_left hk,ite_eq_left hk]
          exact ite_eq_left (hk.trans ht)
        simp [earlier,hk]
      have h₂ : earlier a i x j = x j := ite_eq_left ht
      rw [orderedChange,orderedChange,h₁,h₂]
    rw [← Finset.sum_erase_add _ _ hi,Finset.sum_congr rfl he,
      ih _ (Finset.erase_ssubset hi) _ hp,orderedChange,hu]
    exact sub_add_sub_cancel' _ _ _

variable {r C : ℝ} {f}

namespace Decay

variable (hf : Decay r C f)
include hf

theorem orderedChange_bound : |orderedChange a f j x| ≤ 2*C*r^latticeRadius j := by
  unfold orderedChange
  cases h : latticeRadius j with
  | zero =>
    rw [pow_zero,mul_one,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.bound _) (hf.bound _))
  | succ m =>
    refine (hf.vary m _ _ ?_).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hf.nonneg |>.trans_eq (two_mul C).symm)
        (pow_nonneg hf.pos.le _))
    intro k hk
    have := mem_box_iff_latticeRadius_le.mp hk
    exact Function.update_of_ne (show k ≠ j from fun e => by subst k; omega) _ _

theorem orderedChange_vary (m : ℕ) (y : Site → A) (h : ∀ k ∈ box m, x k = y k) :
    |orderedChange a f j x - orderedChange a f j y| ≤ 2*C*r^(m+1) := by
  have hp (k : Site) (hk : k ∈ box m) : earlier a j x k = earlier a j y k := by
    simp [earlier,h k hk]
  unfold orderedChange
  rw [sub_sub_sub_comm,two_mul,add_mul]
  refine (abs_sub _ _).trans (add_le_add (hf.vary m _ _ ?_) (hf.vary m _ _ hp))
  intro k hk
  by_cases he : k = j
  · subst k
    simp [h j hk]
  rw [Function.update_of_ne he,Function.update_of_ne he,hp k hk]

theorem orderedChanges : HasSum (fun j => orderedChange a f j x) (f x - f (fun _ => a)) := by
  let z (m : ℕ) (k : Site) := if k ∈ box m then x k else a
  have he (m : ℕ) (k : Site) (hk : k ∈ box m) : z m k = x k := ite_eq_left hk
  have hz (m : ℕ) (k : Site) (hk : k ∉ box m) : z m k = a := ite_eq_right hk
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hf.pos.le hf.lt)
  have ht' := (tendsto_add_atTop_iff_nat 1).mpr ht
  have hf' : Tendsto (fun m => f (z m)) atTop (𝓝 (f x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun m => (Real.dist_eq _ _).trans_le (hf.vary m _ _ (he m)))
      (by simpa only [mul_zero] using ht'.const_mul C)
  have hp (j : Site) : Tendsto (fun m => orderedChange a f j (z m)) atTop (𝓝 (orderedChange a f j x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun m => (Real.dist_eq _ _).trans_le (hf.orderedChange_vary a j (z m) m x (he m)))
      (by simpa only [mul_zero] using ht'.const_mul (2*C))
  have hb := (summable_sites hf.pos.le hf.lt).mul_left (2*C)
  have hs : Summable (fun j => orderedChange a f j x) :=
    Summable.of_norm_bounded hb (fun j => (Real.norm_eq_abs _).trans_le (hf.orderedChange_bound a j x))
  have hu := tendsto_tsum_of_dominated_convergence
    (f := fun m j => orderedChange a f j (z m)) hb hp
    (.of_forall fun m j => (Real.norm_eq_abs _).trans_le (hf.orderedChange_bound a j (z m)))
  have hv (m : ℕ) : ∑' j, orderedChange a f j (z m) = f (z m) - f (fun _ => a) :=
    (tsum_eq_sum (s := box m) (fun j hj => orderedChange_default a f j _ (hz m j hj))).trans
      (orderedChange_finite a f _ _ (hz m))
  exact (tendsto_nhds_unique hu ((hf'.sub_const (f (fun _ => a))).congr
    fun m => (hv m).symm)) ▸ hs.hasSum

end Decay
end UniqueCFT.Report.Projection
end
