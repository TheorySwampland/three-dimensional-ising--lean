module

public import UniqueCFT.Entropy.Repair.Bent
public import UniqueCFT.Entropy.Repair.BackFill
import Mathlib.Tactic.Linarith

/-! The two physical reserves need not have equal radii. In the
original plane both contain the disk of the smaller radius. A
strictly improved quadratic margin leaves room for the change of
radius and both fractional coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc
open Geometry.Collar.Chart Geometry.RepairRadius
open BackPlace (anchor radius Controls)

variable {g : Bend} {β b ρ : ℝ} {z u v : ℂ}

theorem common_guard (h : Controls g β b ρ) (hw : g.X ≤ 1024*g.d)
    (hd : 64*g.X^2 ≤ ρ*g.d) : Guard g ρ b := by
  refine ⟨h.reserve_disk,h.aperture,h.small,?_,hw,hd⟩
  linarith only [h.width,h.angle,h.large,mul_le_mul_of_nonneg_left h.reserve.1 h.aperture.le]

theorem unbent_free (h : Controls g β b ρ) (hz : bend u ∈ free g ρ) :
    u ∈ Splice.free g ρ := by
  rintro ((ha|hf)|hl)
  · by_cases ht : u ∈ g.flip (BackPlace.patch g)
    · exact hz (.inr ⟨u,.inr ht,rfl⟩)
    exact hz (.inl (.inl ⟨u,⟨ha,ht⟩,rfl⟩))
  · exact hz (.inl (.inr ⟨u,hf.imp id (fun hu => pole_mono h.pos hu h.reserve.2),rfl⟩))
  exact hz (.inr ⟨u,.inl hl,rfl⟩)

theorem free_margin (hg : Guard g ρ b) (hz : u ∈ Splice.free g ρ) (hx : u.re ≤ 0) :
    2*ρ*u.im ≤ 10^7 * ‖u‖^2 := by
  rcases le_or_gt u.im 0 with hy|hy
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hg.reserve.pos).le hy).trans
      (by positivity)
  have he : g.X^2 ≤ 1048576*u.re^2 + ρ*u.im/32 := by
    rcases lt_or_ge u.re (-11*g.d/2) with hl|hl
    · have h₁ : g.X ≤ 1024*(-u.re) := by linarith only [hl,hg.wide,g.radius]
      have h₂ := pow_le_pow_left₀ g.wide.le h₁ 2
      linarith only [h₂,mul_pos hg.reserve.pos hy]
    have hu : g.d/2 < u.im :=
      lt_of_not_ge fun ht => free_avoid hz (g.edge.outside u hl hx hy.le ht)
    linarith only [mul_lt_mul_of_pos_left hu hg.reserve.pos,hg.deep,sq_nonneg u.re]
  have hu := hg.outside (free_rev hz)
  change 0 ≤ (g.X-u.re)^2 + (-g.Y-u.im)^2 + 2*ρ*(-g.Y-u.im) at hu
  have hv := pow_le_pow_left₀ g.high.le
    (show g.Y ≤ g.X by linarith only [g.short,g.narrow,g.radius]) 2
  rw [Complex.sq_norm,Complex.normSq_apply]
  linarith only [hu,hv,he,mul_pos hg.reserve.pos g.high,
    sq_nonneg (g.X+u.re),sq_nonneg (g.Y-u.im),sq_nonneg u.im,sq_nonneg u.re]

private theorem bottom (hg : Guard g ρ b) (hz : u ∈ Splice.free g ρ)
    (hx : u.re ∈ Icc (-2*g.X) (2*g.X)) (hy : -ρ ≤ u.im) : -g.d/2 ≤ u.im := by
  by_contra! ha
  have h₁ := mul_nonneg (sub_nonneg.mpr hy)
    (neg_nonneg.mpr (show u.im ≤ 0 by linarith only [ha,g.radius]))
  have h₂ := sq_le_sq' (a := u.re) (b := 2*g.X)
    (by linarith only [hx.1]) hx.2
  have h₃ := mul_lt_mul_of_pos_left ha hg.reserve.pos
  linarith only [hg.outside hz,h₁,h₂,h₃,hg.deep,sq_nonneg g.X]

theorem inside_cap (hg : Guard g ρ b) (hz : u ∈ Splice.free g ρ)
    (hx : -g.d/4 ≤ u.re) (hx' : u.re ≤ 0) (hn : ‖g.rev u‖ < ρ/2) :
    u.re < 0 ∧ dist u (pole g.T) < g.T := by
  have hy := (neg_le_abs _).trans ((Complex.abs_im_le_norm (g.rev u)).trans hn.le)
  have hy' := (le_abs_self _).trans ((Complex.abs_im_le_norm (g.rev u)).trans hn.le)
  have hu := bottom hg (free_rev hz) (by
    change g.X-u.re ∈ _
    constructor <;> linarith only [hx,hx',g.narrow,g.radius]) (by
      linarith only [hy,hg.reserve.pos])
  change -g.d/2 ≤ -g.Y-u.im at hu
  change -g.Y-u.im ≤ ρ/2 at hy'
  have hl := bottom hg hz
    (by constructor <;> linarith only [hx,hx',g.narrow,g.radius])
    (by linarith only [hy',hg.thickness,g.short,g.radius])
  have hu' : u.im ≤ g.d/2 := by linarith only [hu,g.high]
  have hh : u.im < 0 := lt_of_not_ge fun ht =>
    free_avoid hz (g.edge.outside u (by linarith only [hx,g.radius]) hx' ht hu')
  have hr : u.re < 0 := hx'.lt_of_ne fun he => by
    have ht := hg.outside hz
    rw [he] at ht
    linarith only [ht,mul_neg_of_pos_of_neg
      (show 0 < u.im + 2*ρ by linarith only [hg.thickness,hl,g.radius]) hh]
  refine ⟨hr,?_⟩
  rcases lt_or_ge (-g.Y) u.im with he|he
  · have ht : dist u (pole (7*g.T/8)) < 7*g.T/8 := lt_of_not_ge fun ht =>
      hz (Or.inr (Or.inl (g.outer (by linarith only [hx,g.radius]) hx' he hu' ht)))
    exact pole_mono (by linarith only [g.total]) ht (by linarith only [g.total])
  have hs : g.X^2 ≤ 2*g.T*g.Y := by
    rw [g.span,g.rise,mul_pow]
    nlinarith only [congrArg (fun x => g.T^2*x) (Real.sin_sq_add_cos_sq g.α),
      mul_nonneg (sq_nonneg g.T) (sq_nonneg (1-Real.cos g.α))]
  have h₁ := sq_le_sq' (a := u.re) (b := g.d/4)
    (by linarith only [hx]) (by linarith only [hx',g.radius])
  have h₂ := sq_le_sq' (a := u.im) (b := g.d/2)
    (by linarith only [hl]) hu'
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 48*g.d by linarith only [g.radius]) g.narrow 2
  rw [← sq_lt_sq₀ dist_nonneg g.total.le]
  linarith only [pole_dist u g.T,hs,h₁,h₂,h₃,mul_le_mul_of_nonneg_left he g.total.le,
    sq_pos_of_pos g.radius]

end UniqueCFT.Entropy.Repair.Warp
end

