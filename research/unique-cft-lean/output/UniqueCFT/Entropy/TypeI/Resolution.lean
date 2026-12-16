module

public import UniqueCFT.Entropy.TypeI.Corner
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
A family of mutually orthogonal self-adjoint idempotents resolves
the identity strongly if its common kernel is zero. No countability
assumption on the family is needed here.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem resolution (p : ι → H →L[ℂ] H)
    (ha : ∀ i, star (p i) = p i)
    (hd : ∀ i, p i * p i = p i)
    (ho : ∀ i j, i ≠ j → p i * p j = 0)
    (hz : ∀ x : H, (∀ i, p i x = 0) → x = 0) (x : H) :
    HasSum (fun i => p i x) x := by
  let E (i : ι) := (p i - 1).ker
  have hm (i : ι) (y : H) : y ∈ E i ↔ p i y = y := by
    change p i y - y = 0 ↔ _
    exact sub_eq_zero
  have hi (i : ι) (v w : H) : inner ℂ (p i v) w = inner ℂ v (p i w) := by
    calc
      _ = inner ℂ v ((star (p i)) w) :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = _ := by rw [ha]
  have hF : OrthogonalFamily ℂ (fun i => ↥(E i)) (fun i => (E i).subtypeₗᵢ) := by
    intro i j h v w
    change inner ℂ v.val w.val = 0
    rw [← (hm i _).mp v.property,← (hm j _).mp w.property,hi]
    change inner ℂ v.val ((p i * p j) w.val) = _
    rw [ho _ _ h]
    simp
  let f (i : ι) : E i := ⟨p i x,(hm i _).mpr (DFunLike.congr_fun (hd i) x)⟩
  have hv : Summable (fun i => p i x) := by
    apply (hF.summable_iff_norm_sq_summable f).mpr
    apply summable_of_sum_le (c := ‖x‖^2) (fun _ => sq_nonneg _)
    intro s
    have he : (inner ℂ x (∑ i ∈ s, p i x)).re = ∑ i ∈ s, ‖f i‖^2 := by
      rw [inner_sum,Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (inner ℂ x (p i x)).re = ‖p i x‖^2
      have hp : p i (p i x) = p i x := DFunLike.congr_fun (hd i) x
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),hi,hp]
      rfl
    have hb : ‖∑ i ∈ s, p i x‖^2 = ∑ i ∈ s, ‖f i‖^2 := hF.norm_sum f s
    rw [← hb]
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_cases h : ‖∑ i ∈ s, p i x‖ = 0
    · exact h.trans_le (norm_nonneg _)
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
    rw [← sq,hb,← he]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have ht : ∑' i, p i x = x := by
    apply sub_eq_zero.mp
    apply hz
    intro i
    rw [map_sub,(p i).map_tsum hv,tsum_eq_single i,sub_eq_zero]
    · exact DFunLike.congr_fun (hd i) x
    intro j h
    exact DFunLike.congr_fun (ho i j h.symm) x
  have hs := hv.hasSum
  rw [ht] at hs
  exact hs

end UniqueCFT.Entropy.TypeI
end
