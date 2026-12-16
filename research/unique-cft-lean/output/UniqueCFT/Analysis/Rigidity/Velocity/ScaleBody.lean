module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleExtend
import Mathlib.Tactic.Linarith

/-! Extension to any nonempty complete convex target. The test
direction is the normal at the nearest point to the mean forecast. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset Set
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem Body.test_distance (B : Body E) {c : E} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ (g : E →L[ℝ] ℝ) (a : ℝ), (∀ z ∈ B.carrier, a ≤ g z) →
      a ≤ g c+‖g‖*Real.sqrt d) :
    ‖B.project c-c‖^2 ≤ d := by
  let g : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E (B.project c-c)
  have hn : ‖g‖ = ‖B.project c-c‖ := (InnerProductSpace.toDual ℝ E).norm_map _
  have hm : ∀ z ∈ B.carrier, g (B.project c) ≤ g z := by
    intro z hz
    apply sub_nonneg.mp
    rw [← map_sub]
    change 0 ≤ ⟪B.project c-c,z-B.project c⟫
    rw [← neg_sub c (B.project c),inner_neg_left]
    exact neg_nonneg.mpr (B.normal c hz)
  have hh := sub_le_iff_le_add'.mpr (h g (g (B.project c)) hm)
  rw [← map_sub,hn] at hh
  change ⟪B.project c-c,B.project c-c⟫ ≤ _ at hh
  rw [real_inner_self_eq_norm_sq,pow_two] at hh
  rcases (norm_nonneg (B.project c-c)).eq_or_lt with he|he
  · simpa [← he] using hd
  exact ((sq_le_sq₀ he.le (Real.sqrt_nonneg d)).mpr
    ((mul_le_mul_iff_right₀ he).mp hh)).trans_eq (Real.sq_sqrt hd)

namespace Blend

variable [Fintype ι] [Nonempty ι]
    {u : ℝ → ℝ} {C L ε A D m δ : ℝ} {x v : ι → E} {y : E}

theorem extend_body (h : Blend u C L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (B : Body E) (hD : 0 ≤ D) (hr : ∀ r, |u r-A| ≤ D) (hB : D+(2*L+ε) ≤ A-m)
    (hi : ∀ i j, ‖v j-v i-A • (x j-x i)‖ ≤ D*‖x j-x i‖)
    (ha : ∀ i, ∃ z ∈ B.carrier, ‖z-(v i+ray u (y-x i))‖ ≤ ε*‖y-x i‖) :
    ∃ w ∈ B.carrier, ∀ i, Increment A m (x i) y (v i) w := by
  have he : D ≤ A-m := by linarith only [hB,hL,hε]
  by_contra hn
  obtain ⟨p,hp,ht,ho⟩ := Increment.closed_obstruction B.convex B.complete.isClosed hD he hi hn
  refine (ho _ (B.mem _)).not_ge (B.test_distance ?_ ?_)
  · exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hD (hD.trans he)).mpr he))
        (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)))
  intro g a hg
  apply h.test hL hε hp ht hD hr hB
  intro i
  obtain ⟨z,hz,he⟩ := ha i
  have hh := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (g.le_opNorm (z-(v i+ray u (y-x i)))))
  rw [map_sub] at hh
  exact (hg z hz).trans (sub_le_iff_le_add'.mp
    (hh.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))

theorem extend_closed (h : Blend u C ε) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    (hi : ∀ i j, Increment ((C+1)/2) (1-δ) (x i) (x j) (v i) (v j))
    (ha : ∀ i, ∃ z ∈ S, ‖z-(v i+ray u (y-x i))‖ ≤ 2*ε*‖y-x i‖) :
    ∃ w ∈ S, ∀ i, Increment ((C+1)/2) (1-δ-4*ε) (x i) y (v i) w := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨z,hz,_⟩ := ha i
  let B : Body E := ⟨S,⟨z,hz⟩,hs.isComplete,hc⟩
  have hC := (h.bounds 0).1.trans (h.bounds 0).2
  apply h.extend_body hε (show 0 ≤ 2*ε by linarith) B
    (show 0 ≤ (C-1)/2+δ by linarith) (h.midpoint hδ) (by linarith) _ ha
  intro i j
  rw [show (C-1)/2+δ = (C+1)/2-(1-δ) by linarith]
  exact hi i j

end Blend
end UniqueCFT.Rigidity.Velocity
end
