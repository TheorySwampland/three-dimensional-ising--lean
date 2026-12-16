module

public import UniqueCFT.Analysis.Rigidity.Straighten
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer of the two geometric estimates under local two-sided
comparison of residuals and under invertible first derivatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.LocalContraction

open Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {v w : E → ℝ} {C : ℝ}

theorem compare (h : LocalContraction v)
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x)
    (hC : 1 ≤ C) (hc : ∀ᶠ x in 𝓝 (0:E), w x ≤ C*v x ∧ v x ≤ C*w x) :
    LocalContraction w := by
  intro r hr
  have hC₀ := zero_lt_one.trans_le hC
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hc
  obtain ⟨S,hn,hsub,⟨q⟩,D,hD,α,hα,hp⟩ := h _ (lt_min hs hr)
  have hb (x : E) (hx : x ∈ S) := hs' (closedBall_subset_closedBall (min_le_left s r) (hsub hx))
  have hval {x y : E} {L : ℝ} (hx : x ∈ S) (hy : y ∈ S)
      (hL : 0 < L) (hl : v y ≤ L*v x) : w y ≤ C*L*C*w x := by
    refine (hb _ hy).1.trans ((mul_le_mul_of_nonneg_left hl hC₀.le).trans ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hb _ hx).2 hL.le) hC₀.le).trans_eq ?_
    ring
  let K := max (C*D*C) (D*C^α)
  refine ⟨S,hn,hsub.trans (closedBall_subset_closedBall (min_le_right s r)),?_,
    K,lt_of_lt_of_le (by positivity : 0 < C*D*C) (le_max_left _ _),α,hα,?_⟩
  · have he : q.C ≤ C*q.C*C := (le_mul_of_one_le_left q.pos.le hC).trans
      (le_mul_of_one_le_right (by have := q.pos; positivity) hC)
    refine ⟨⟨q.path,C*q.C*C,q.one.trans he,q.start,q.finish,q.stays,?_,?_,?_⟩⟩
    · exact fun t ht x hx => hval hx (q.stays t ht x hx) q.pos (q.height t ht x hx)
    · exact fun x hx t ht u hu => (q.speed x hx t ht u hu).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
          (norm_nonneg _)) (abs_nonneg _))
    · exact fun t ht x hx y hy => (q.space t ht x hx y hy).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  filter_upwards [hp,hn] with x hx hx'
  obtain ⟨p,h₀,h₁,hm,hl⟩ := hx
  refine ⟨p,h₀,?_,?_,?_⟩
  · have he := (hb _ (hm 1 (right_mem_Icc.mpr zero_le_one)).1).1
    rw [h₁,mul_zero] at he
    exact he.antisymm (hw _)
  · intro t ht
    exact ⟨(hm t ht).1,(hval hx' (hm t ht).1 hD (hm t ht).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _))⟩
  intro t ht u hu
  refine (hl t ht u hu).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hl' := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hv _) (hb _ hx').2 hα.1.le) hD.le
  rw [Real.mul_rpow hC₀.le (hw _),← mul_assoc] at hl'
  exact hl'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hw _) _))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem image_of_strict [CompleteSpace F] {G : F → E} {L : F ≃L[ℝ] E}
    (h : LocalContraction (v ∘ G)) (hv : ∀ x, 0 ≤ v x)
    (hz : G 0 = 0) (hd : HasStrictFDerivAt G (L : F →L[ℝ] E) 0) :
    LocalContraction v := by
  let g := hd.localInverse G L 0
  obtain ⟨K,U,hU,hu⟩ := hd.exists_lipschitzOnWith
  obtain ⟨B,V,hV,hv'⟩ := hd.to_localInverse.exists_lipschitzOnWith
  have hx : G ⁻¹' V ∈ 𝓝 (0:F) := hd.continuousAt hV
  have hg : ∀ᶠ x in 𝓝 (0:F), g (G x) = x := hd.eventually_left_inverse
  let C := max 1 (max (K:ℝ) B)
  refine h.image_of_lipschitz hv hz (hd.map_nhds_eq_of_equiv.trans (congrArg _ hz))
    (g := g) (C := C) (le_max_left _ _) (U := U ∩ G ⁻¹' V ∩ {x | g (G x) = x})
    (inter_mem (inter_mem hU hx) hg) ?_
  rintro x ⟨⟨hx,hx'⟩,he⟩
  refine ⟨he,?_⟩
  rintro y ⟨⟨hy,hy'⟩,he'⟩
  have hl : ‖g (G y)-g (G x)‖ ≤ (B:ℝ)*‖G y-G x‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp hv' hy' hx'
  change g (G x) = x at he
  change g (G y) = y at he'
  rw [he,he'] at hl
  exact ⟨(lipschitzOnWith_iff_norm_sub_le.mp hu hy hx).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)),
    hl.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      (le_max_right _ _)) (norm_nonneg _))⟩

end UniqueCFT.Rigidity.LocalContraction
end
