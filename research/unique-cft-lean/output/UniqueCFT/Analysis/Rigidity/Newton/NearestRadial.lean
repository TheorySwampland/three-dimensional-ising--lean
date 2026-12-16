module

public import UniqueCFT.Analysis.Rigidity.Newton.Tracks
import Mathlib.Tactic.Positivity

/-! A transverse power does not change the angular targets. Either
the radius is already short, or the angular estimate survives with a
smaller exponent. The uniform comparison is preserved since the
second radius is at most the first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {L U : ℝ} {f v : (E × ℝ) × ℝ → ℝ}

omit [NormedSpace ℝ E] in
theorem positive_rectangle {P : E × ℝ → Prop} (h : ∀ᶠ z in 𝓝 (a,(0:ℝ)), P z) :
    ∃ δ > (0:ℝ), ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ, P (y,r) := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨δ/2,half_pos hδ,fun y hy r hr => he _ ?_⟩
  rw [← ball_prod_same]
  refine ⟨ball_subset_ball (half_le_self hδ.le) hy,?_⟩
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hr.1]
  exact hr.2.trans_lt (half_lt_self hδ)

private theorem min_power {r t α : ℝ} (n : ℕ) (hr : r ∈ Ioc (0:ℝ) 1)
    (ht : 0 ≤ t) (hα : α ≤ 1) :
    min r (t^α) ≤ (r^n*t)^(α*((n+1:ℕ):ℝ)⁻¹) := by
  have hp := le_min hr.1.le (Real.rpow_nonneg ht α)
  have hw := mul_nonneg (pow_nonneg hr.1.le n) ht
  apply (pow_le_pow_iff_left₀ hp (Real.rpow_nonneg hw _) (Nat.succ_ne_zero n)).mp
  rw [Real.rpow_mul hw,Real.rpow_inv_natCast_pow (Real.rpow_nonneg hw _) (Nat.succ_ne_zero n),
    Real.mul_rpow (pow_nonneg hr.1.le n) ht,pow_succ]
  exact mul_le_mul ((pow_le_pow_left₀ hp (min_le_left _ _) n).trans
    (Real.self_le_rpow_of_le_one (pow_nonneg hr.1.le n) (pow_le_one₀ hr.1.le hr.2) hα))
    (min_le_right _ _) hp (Real.rpow_nonneg (pow_nonneg hr.1.le n) _)

theorem Targets.radial (p : Targets f a L U) (n : ℕ)
    (he : ∀ u ∈ Icc L U, ∀ᶠ x in 𝓝 ((a,(0:ℝ)),u), v x = x.1.2^n*f x) :
    Nonempty (Targets v a L U) := by
  have hu : ∀ᶠ z in 𝓝 (a,(0:ℝ)), ∀ u ∈ Icc L U, v (z,u) = z.2^n*f (z,u) :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun z u => v (z,u) = z.2^n*f (z,u)) he
  obtain ⟨ε₀,hε₀,hv₀⟩ := positive_rectangle hu
  obtain ⟨γ,hγ,hi'⟩ := p.inside
  let ε := min ε₀ γ
  have hε : 0 < ε := lt_min hε₀ hγ
  have hv (y : E) (hy : y ∈ ball a ε) (r : ℝ) (hr : r ∈ Ioc (0:ℝ) ε) :=
    hv₀ y (ball_subset_ball (min_le_left ε₀ γ) hy)
      r (Ioc_subset_Ioc_right (min_le_left ε₀ γ) hr)
  refine ⟨⟨p.B,p.left,p.right,p.branch,p.inside,?_,?_⟩⟩
  · obtain ⟨δ,hδ,h⟩ := p.uniform
    refine ⟨min ε δ,lt_min hε hδ,fun K hK => ?_⟩
    obtain ⟨C,hC,hb⟩ := h K hK
    refine ⟨C,hC,fun y hy r hr u hu z hz s hs w hw hb' => ?_⟩
    have hc := hb y (ball_subset_ball (min_le_right ε δ) hy) r
      (Ioc_subset_Ioc_right (min_le_right ε δ) hr) u hu
      z (ball_subset_ball (min_le_right ε δ) hz) s hs w hw hb'
    rw [hv z (ball_subset_ball (min_le_left ε δ) hz) s
      ⟨hs.1,hs.2.trans (hr.2.trans (min_le_left _ _))⟩ w hw,
      hv y (ball_subset_ball (min_le_left ε δ) hy) r
      (Ioc_subset_Ioc_right (min_le_left ε δ) hr) u hu,
      abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hs.1,abs_of_pos hr.1,mul_left_comm C]
    exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 n) hc (abs_nonneg _)
      (pow_nonneg hr.1.le n)
  obtain ⟨D,hD,α,hα,δ,hδ,hh⟩ := p.short
  have hm : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  refine ⟨D,hD,α*((n+1:ℕ):ℝ)⁻¹,⟨mul_pos hα.1 (by positivity),
    (mul_le_of_le_one_left (by positivity) hα.2).trans (inv_le_one_of_one_le₀ hm)⟩,
    min ε (min 1 δ),lt_min hε (lt_min one_pos hδ),fun y hy r hr u hu => ?_⟩
  have hδ' := (min_le_right ε (min 1 δ)).trans (min_le_right 1 δ)
  have h₁ := (min_le_right ε (min 1 δ)).trans (min_le_left 1 δ)
  have hb := min_power n (r := r) ⟨hr.1,hr.2.trans h₁⟩ (abs_nonneg (f ((y,r),u))) hα.2
  rw [hv y (ball_subset_ball (min_le_left _ _) hy) r
    (Ioc_subset_Ioc_right (min_le_left _ _) hr) u hu,abs_mul,abs_pow,abs_of_pos hr.1]
  by_cases hr' : r ≤ |f ((y,r),u)|^α
  · rw [min_eq_left hr'] at hb
    exact Or.inl (hb.trans (le_mul_of_one_le_left (hr.1.le.trans hb) hD))
  rw [min_eq_right (le_of_not_ge hr')] at hb
  have hD' := mul_le_mul_of_nonneg_left hb (zero_le_one.trans hD)
  rcases hh y (ball_subset_ball hδ' hy) r (Ioc_subset_Ioc_right hδ' hr) u hu with
    h | ⟨b,hb,hf,hd,hl⟩
  · exact Or.inl (h.trans hD')
  have hi := hv y (ball_subset_ball (min_le_left _ _) hy) r
    (Ioc_subset_Ioc_right (min_le_left _ _) hr)
  have hγ' := (min_le_left ε (min 1 δ)).trans (min_le_right ε₀ γ)
  refine Or.inr ⟨b,hb,?_,hd.trans hD',hl⟩
  rw [hi _ (hi' y (ball_subset_ball hγ' hy) r (Ioc_subset_Ioc_right hγ' hr) b hb),hf,mul_zero]

end UniqueCFT.Rigidity.Newton
end
