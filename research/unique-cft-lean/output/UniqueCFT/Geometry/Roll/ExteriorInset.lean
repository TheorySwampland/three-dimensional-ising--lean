module

public import UniqueCFT.Geometry.Roll.ExteriorCover
public import UniqueCFT.Geometry.Roll.ForwardMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tip disk is preserved by real disk automorphisms. A backward
step pushes the compact rear into the open sweep, after which an
arbitrarily small contraction also moves the tip circle inside. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric Filter
open scoped Topology

variable {d ψ x y : ℝ} {z : ℂ}

theorem g_comm (hx : 1+(x:ℂ)*z ≠ 0) (hy : 1+(y:ℂ)*z ≠ 0) :
    g x (g y z) = g y (g x z) := by
  change (g y z+x)/(1+x*g y z) = (g x z+y)/(1+y*g x z)
  rw [← mul_div_mul_right _ _ hy,← mul_div_mul_right (g x z+y) _ hx,
    add_mul,add_mul,add_mul,add_mul,one_mul,one_mul,mul_assoc,mul_assoc,
    g_mul hx,g_mul hy]
  congr 1 <;> ring

theorem image_sweep_den (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32)
    (hz : z ∈ sweep d ψ) : 1+(x:ℂ)*z ≠ 0 := by
  by_cases he : z ∈ closedBall (0:ℂ) 1
  · exact g_den ((mul_le_of_le_one_right (abs_nonneg x)
      (mem_closedBall_zero_iff.mp he)).trans_lt (by linarith only [hx]))
  exact image_rear_den hd hx (subset_closure (show z ∈ rear d ψ from ⟨hz,he⟩))

theorem image_sweep_open (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    IsOpen (g x '' sweep d ψ) :=
  g_open_window (by linarith only [hx]) (open_sweep _ _) fun _ => image_sweep_den hd hx

theorem image_sweep_cases (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    g x '' sweep d ψ ⊆ closedBall 0 1 ∪ g x '' rear d ψ := by
  rintro _ ⟨z,hz,rfl⟩
  by_cases he : z ∈ closedBall (0:ℂ) 1
  · exact .inl (mem_closedBall_zero_iff.mpr (le_of_not_gt fun h =>
      ((g_out (by linarith only [hx]) (image_sweep_den hd hx hz)).mp h).not_ge
        (mem_closedBall_zero_iff.mp he)))
  exact .inr ⟨z,⟨hz,he⟩,rfl⟩

theorem image_sweep_bound (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    g x '' sweep d ψ ⊆ closedBall 0 16 :=
  (image_sweep_cases hd hx ψ).trans (union_subset
    (closedBall_subset_closedBall (by norm_num)) (image_rear_bound hd hx ψ))

theorem image_sweep_seam (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    g x '' sweep d ψ \ (ball 0 1 ∪ g x '' rear d ψ) ⊆ sphere 0 1 := by
  rintro z ⟨hz,he⟩
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp
    ((image_sweep_cases hd hx ψ hz).resolve_right fun h => he (.inr h)))
    (le_of_not_gt fun h => he (.inl (mem_ball.mpr h))))

theorem image_sweep_subset (d : ℝ) (hx : |x| ≤ 1/32) (hp : 0 ≤ ψ) :
    ball 0 1 ∪ g x '' rear d ψ ⊆ g x '' sweep d ψ := by
  refine union_subset ?_ (image_mono sdiff_subset)
  rw [← g_disk (show |x| < 1 by linarith only [hx])]
  exact image_mono fun z hz => ⟨0,⟨le_rfl,hp⟩,by rwa [center_zero,← mem_ball]⟩

theorem sweep_inset (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioo 0 π) (hx : |x| ≤ 1/32) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[<] (1:ℝ), ∀ z ∈ closure (g x '' sweep d ψ),
      s • g (-y) z ∈ g x '' sweep d ψ := by
  have hr := (compact_rear hd ψ).image_of_continuousOn (f := g x)
    (fun _ hz => (g_continuousAt (image_rear_den hd hx hz)).continuousWithinAt)
  have hc : closure (g x '' sweep d ψ) ⊆ closedBall 0 1 ∪ g x '' closure (rear d ψ) :=
    closure_minimal ((image_sweep_cases hd hx ψ).trans
      (union_subset_union Subset.rfl (image_mono subset_closure)))
      (isClosed_closedBall.union hr.isClosed)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num)] with y hy
  have hsub : g x '' (g (-y) '' closure (rear d ψ)) ⊆ g x '' sweep d ψ :=
    image_mono (inverse_rear hd hp hy)
  have hcpt := (rear_image_compact hd hy ψ).image_of_continuousOn (f := g x)
    (fun _ hz => (g_continuousAt
      (image_sweep_den hd hx (inverse_rear hd hp hy hz))).continuousWithinAt)
  obtain ⟨U,V,hU,_,hu,hv,hprod⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1:ℝ))) hcpt
    ((image_sweep_open hd hx ψ).preimage
      (show Continuous (fun p : ℝ × ℂ => p.1 • p.2) by fun_prop)) (by
        rintro ⟨s,w⟩ ⟨hs,hw⟩
        change s = 1 at hs
        subst s
        simpa using hsub hw)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),
    (hU.eventually_mem (hu (mem_singleton _))).filter_mono nhdsWithin_le_nhds] with s hs hs'
  intro z hz
  rcases hc hz with ht|⟨w,hw,rfl⟩
  · have hy' : |-y| < 1 := by rw [abs_neg,abs_of_pos hy.1]; linarith only [hy.2]
    have he := g_den ((mul_le_of_le_one_right (abs_nonneg (-y))
      (mem_closedBall_zero_iff.mp ht)).trans_lt hy')
    have hb : ‖g (-y) z‖ ≤ 1 := le_of_not_gt fun h =>
      ((g_out hy' he).mp h).not_ge (mem_closedBall_zero_iff.mp ht)
    apply image_sweep_subset _ hx hp.1.le
    left
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact (mul_le_of_le_one_right hs.1.le hb).trans_lt hs.2
  rw [g_comm (rear_den hd hy hw) (image_rear_den hd hx hw)]
  exact hprod (a := (s,g x (g (-y) w))) ⟨hs',hv (mem_image_of_mem _ (mem_image_of_mem _ hw))⟩

end UniqueCFT.Geometry.Roll
end
