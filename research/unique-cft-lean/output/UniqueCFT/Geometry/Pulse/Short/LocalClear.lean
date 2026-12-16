module

public import UniqueCFT.Geometry.Pulse.Short.Interior
public import UniqueCFT.Geometry.Pulse.Short.Separation
public import UniqueCFT.Geometry.Pulse.Open
import Mathlib.Tactic.Linarith

/-! A bounded external arm may touch the rail outside the marked
interval. At a point strictly separated from its closure we can choose
a platform whose entire opening stays away from that arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set Metric

variable {a L ρ s x δ : ℝ} {i : Rails a L} {U : Set Point}

theorem Platform.preimage_near (p : Platform i 128 ρ s x) (hB : p.B = 0) (hr : ρ ≤ s)
    {z : ℂ} (hz : |z.re| ≤ ρ) (hu : z.im ∈ Icc 0 ρ) :
    dist (p.F.symm (plane z)) (0,x,i.g x) ≤ 2*s := by
  have hs := p.room.height
  have hρ := p.room.width
  have hq : 0 ≤ z.im * (ρ/s) := mul_nonneg hu.1 (div_pos hρ hs).le
  have hq' : z.im * (ρ/s) ≤ s :=
    (mul_le_of_le_one_right hu.1 ((div_le_one hs).mpr hr)).trans (hu.2.trans hr)
  have hv : 0 ≤ (ρ/s)⁻¹ * z.im := mul_nonneg (inv_pos.mpr (div_pos hρ hs)).le hu.1
  have hv' : (ρ/s)⁻¹ * z.im ≤ s := by
    rw [inv_mul_le_iff₀ (div_pos hρ hs),div_mul_cancel₀ _ hs.ne']
    exact hu.2
  rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
  change |(p.F.symm (plane z)).1 - 0| ≤ _ ∧
    |(p.F.symm (plane z)).2.1 - x| ≤ _ ∧ |(p.F.symm (plane z)).2.2 - i.g x| ≤ _
  have hF : p.F.symm (plane z) =
      nullMove x p.B (2*p.B*x-p.offset) (boost (ρ/s)⁻¹ (plane z)) := rfl
  rw [hF]
  simp only [nullMove,boost,plane,
    Platform.offset,hB,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,
    add_zero,div_inv_eq_mul,add_sub_cancel_right]
  exact ⟨(abs_of_nonneg hq).trans_le (by linarith only [hq',hs] : z.im * (ρ/s) ≤ 2*s),
    by linarith only [hz,hr,hs],abs_le.mpr ⟨by linarith only [hv,hs],
      by linarith only [hv',hs]⟩⟩

theorem Platform.inside_near (p : Platform i 128 ρ s x) (hr : ρ ≤ s) (hd : s ≤ δ)
    (ho : IsOpen U) (hi : U ⊆ region i.g)
    (ha : ∀ y, |y-x| ≤ s → |i.g y-i.g x| < δ)
    (hc : ∀ q ∈ U, ∀ y ∈ ball (0,x,i.g x) (3*δ), spacelike q y)
    {f : Profile} (hf : 0 ≤ f) (hs : ∀ y, f y ≠ 0 → |y-x| ≤ width 128 * ρ)
    (hm : ∀ y, f y ≤ s/(2*128)) : U ⊆ region (p.roof+f) := by
  have hpos := p.room.height.trans_le hd
  refine interior_maximal ?_ ho
  intro q hq
  have hq' := pos_of_mem (hi hq)
  refine ⟨hq',fun y => ?_⟩
  by_cases h : (p.roof+f) y = i.g y
  · rw [h]
    exact le_cover (hi hq) _
  have hy : |y-x| ≤ s := by
    have he : |y-x| ≤ ρ/128 := by
      by_cases hz : f y = 0
      · exact p.supported y fun he => h (by rw [Pi.add_apply,hz,add_zero,he])
      exact (hs y hz).trans (width_small (by norm_num) p.room.width)
    linarith only [he,hr,p.room.width]
  have he : ((0,y,(p.roof+f) y) : Point) ∈ ball (0,x,i.g x) (3*δ) := by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_self,abs_zero,Pi.add_apply]
    have h' := abs_lt.mp (ha y hy)
    refine ⟨by positivity,by linarith only [hy,hd,hpos],abs_lt.mpr ⟨?_,?_⟩⟩
    · linarith only [p.above y,h'.1,show 0 ≤ f y from hf y,hpos]
    · linarith only [p.rise y,hm y,hd,h'.2,hpos]
  have ht := hc q hq _ he
  rw [cover,← sub_le_iff_le_add',le_div_iff₀ hq']
  simp only [spacelike,sub_zero] at ht
  linarith only [ht]

/-- The width and height can approach zero together with arbitrary
Lipschitz constant on the underlying rail. -/
theorem guarded_platform_near (h : i.Guarded) (hx : x ∈ Ioo 0 L)
    (ho : IsOpen U) (hi : U ⊆ region i.g) (hc : IsCompact (closure U))
    (hs : ∀ q ∈ closure U, spacelike q (0,x,i.g x)) :
    ∃ ρ s : ℝ, ∃ p : Platform i 128 ρ s x,
      (∀ q ∈ p.F '' U, ∀ z : ℂ, |z.re| ≤ ρ → z.im ∈ Icc 0 ρ → spacelike q (plane z)) ∧
      ∀ f : Profile, 0 ≤ f → (∀ y, f y ≠ 0 → |y-x| ≤ width 128 * ρ) →
        (∀ y, f y ≤ s/(2*128)) → U ⊆ region (p.roof+f) := by
  obtain ⟨ε,hε,h⟩ := isOpen_iff.mp (isOpen_spacelike_family hc continuous_id) (0,x,i.g x)
    (fun q hq => space_symm (hs q hq))
  obtain ⟨d,hd,ha⟩ := Metric.continuousAt_iff.mp (i.g_cont.continuousAt (x := x))
    (ε/4) (by positivity)
  let δ := min (d/2) (ε/4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have he : δ ≤ ε/4 := min_le_right _ _
  obtain ⟨ρ,s,hr,ht,r,hf⟩ := small_room_of_guarded ‹i.Guarded› hx hδ
  obtain ⟨p,hB⟩ := r.platform_of_frame hf
  refine ⟨ρ,s,p,?_,fun f hf hs hm =>
    p.inside_near hr (ht.trans he) ho hi ?_ ?_ hf hs hm⟩
  · rintro _ ⟨q,hq,rfl⟩ z hz hu
    have hm : p.F.symm (plane z) ∈ ball (0,x,i.g x) ε :=
      mem_ball.mpr ((p.preimage_near hB hr hz hu).trans_lt (by linarith only [ht,he,hε]))
    have hv := (p.spacelike_iff _ _).mpr (space_symm (h hm q (subset_closure hq)))
    rwa [p.F.apply_symm_apply] at hv
  · intro y hy
    have hu : dist y x < d := by
      rw [Real.dist_eq]
      linarith only [hy,ht,hd,show δ ≤ d/2 from min_le_left _ _]
    simpa only [Real.dist_eq] using ha hu
  · intro q hq y hy
    exact space_symm (h (ball_subset_ball (by linarith only [hε] : 3*(ε/4) ≤ ε) hy)
      q (subset_closure hq))

end UniqueCFT.Geometry.Pulse.Short
end
