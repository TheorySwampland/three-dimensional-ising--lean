module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Location
import Mathlib.Tactic.Linarith

/-! In the retained strip the horizontal cap never realizes the
minimum. Near the sloping ray only the original annulus is present.
The added parts approach the vertical ray at the inward station. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Metric Set Curve

variable (p : Track) {z : ℂ}

def inward (z : ℂ) := p.axisCut z = z.re ∧ |z.im| < 3*p.ρ
def outside (z : ℂ) := p.axisCut z = p.across z ∧
    |p.high z - (p.r-p.ρ)| < p.ρ ∧
    (p.ρ ≤ |p.across z| → |p.high z - (p.r-p.ρ)| < p.ρ-2*p.δ)

theorem above_hole (hz : z ∈ p.plan.support) (hj : z ∉ p.plan.joint) :
    p.r-p.ρ < dist z (pole p.r) := by
  rcases hz with hz|hz
  · have hk := placed p.rad p.b p.s p.d p.L
    have ht : z ∉ p.center := hz.elim (fun hx => disjoint_left.mp hk.base_left.symm hx)
      (fun hx => disjoint_left.mp hk.base_right.symm hx)
    exact (sub_lt_self _ p.size).trans_le (le_of_not_gt fun hv => ht (Or.inl hv))
  rw [p.joint_eq] at hj
  exact lt_of_not_ge fun ht => hz.2 ⟨ht,fun hx => hj (Or.inr hx)⟩

theorem pocket_strip (hz : z ∈ p.pocket) (hl : |p.axisCut z| ≤ 2*p.ρ) :
    p.inward z := by
  have h₀ : -2*p.ρ ≤ p.axisCut z := by linarith only [(abs_le.mp hl).1]
  obtain ⟨hx,_,hy,hx'⟩ := p.axis_box h₀
  have h₁ : z.re ≤ p.b*p.r := by
    rcases hz with hz|hz
    · exact (p.front_size hz).2.1.le
    exact (p.trail_side hz h₀).le.trans p.length.le
  have h₂ := p.inner_across h₁ (by linarith only [(abs_le.mp hy).1])
  have h₃ := p.pocket_slope hz (abs_le.mpr
    ⟨by linarith only [hx,p.inside,p.size],by linarith only [hx',p.length]⟩) hy
  have h₄ : |z.re| ≤ p.b*p.r :=
    abs_le.mpr ⟨by linarith only [hx,p.inside,p.size],h₁⟩
  have hh : p.axisCut z = z.re := by
    rcases min_choice (min z.re (p.across z)) (p.b*p.r - |z.im|) with he|he
    · rcases min_choice z.re (p.across z) with ha|ha
      · exact he.trans ha
      have hb : p.axisCut z = p.across z := he.trans ha
      linarith only [hb,h₂,p.inside,p.size,(abs_le.mp hl).2]
    change p.axisCut z = _ at he
    linarith only [he,h₃,h₄,p.inside,p.size,(abs_le.mp hl).2]
  rw [hh] at hl
  exact ⟨hh,by linarith only [h₃,hl,p.size]⟩

private theorem lower {x y : ℝ} (hx : |x| ≤ 2*p.ρ) (hy : 0 ≤ y)
    (he : (p.r-p.ρ)^2 < x^2+y^2) : p.r - 3*p.ρ/2 < y := by
  by_contra! ha
  have hu := pow_le_pow_left₀ hy ha 2
  have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at ht
  linarith only [he,hu,ht,mul_le_mul_of_nonneg_right p.room p.size.le,sq_nonneg p.ρ]

private theorem upper_band {x y : ℝ} (he : x^2+y^2 < p.r^2) (hx : p.ρ ≤ |x|) :
    y < p.r-2*p.δ := by
  by_contra! ha
  have hu := pow_le_pow_left₀ p.size.le hx 2
  rw [sq_abs] at hu
  linarith only [he,hu,sq_nonneg (y-p.r),mul_le_mul_of_nonneg_left ha p.rad.le,
    p.margin,mul_pos p.rad p.gap]

private theorem disk_strip (hz : z ∈ disk p.r) (hh : p.r-p.ρ < dist z (pole p.r))
    (hl : |p.axisCut z| ≤ 2*p.ρ) : p.inward z ∨ p.outside z := by
  obtain ⟨hx,_,hy,hx'⟩ := p.axis_box
    (show -2*p.ρ ≤ p.axisCut z by linarith only [(abs_le.mp hl).1])
  have hu := (sq_lt_sq₀ (show 0 ≤ p.r-p.ρ by linarith only [p.room,p.size]) dist_nonneg).mpr hh
  have hv := (sq_lt_sq₀ dist_nonneg p.rad.le).mpr (show dist z (pole p.r) < p.r from hz)
  have hm : |z.im| < p.b*p.r/2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (show |z.re| ≤ 3*(p.b*p.r) from
      abs_le.mpr ⟨by linarith only [hx,p.inside,p.size],by linarith only [hx',p.length]⟩) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at h₁ h₂
    rw [abs_of_neg (pole_below hz).2.2]
    apply lt_of_mul_lt_mul_left _ p.rad.le
    linarith only [h₁,h₂,hu,pole_dist z p.r,mul_le_mul_of_nonneg_right p.width p.length.le,
      mul_le_mul_of_nonneg_left p.inside p.rad.le,sq_nonneg p.ρ,mul_pos p.rad p.size]
  have ht : p.axisCut z = min z.re (p.across z) := by
    refine (min_choice (min z.re (p.across z)) (p.b*p.r - |z.im|)).resolve_right ?_
    intro he
    change p.axisCut z = _ at he
    linarith only [he,hm,p.inside,p.size,(abs_le.mp hl).2]
  rcases min_choice z.re (p.across z) with ha|ha
  · have he := ht.trans ha
    rw [he] at hl
    have hi := p.lower (y := p.r+z.im) hl
      (by linarith only [(abs_lt.mp hm).1,p.width,p.length])
      (by linarith only [hu,pole_dist z p.r])
    exact Or.inl ⟨he,abs_lt.mpr
      ⟨by linarith only [hi,p.size],by linarith only [(pole_below hz).2.2,p.size]⟩⟩
  have he := ht.trans ha
  rw [he] at hl
  have hp : 0 ≤ p.high z := by
    have hi : 2*p.ρ ≤ z.im+p.r := by linarith only [(abs_lt.mp hm).1,p.width,p.inside,p.size]
    have h₁ := mul_le_mul p.c_ge hi (by linarith only [p.size]) p.c_pos.le
    have h₂ := mul_le_mul_of_nonneg_left hx p.u_pos.le
    have h₃ := mul_le_mul_of_nonneg_right p.u_le p.size.le
    linarith only [p.high_eq z,h₁,h₂,h₃,mul_le_mul_of_nonneg_right p.small p.size.le,p.size]
  rw [← p.place_sq] at hu hv
  have hi := p.lower hl hp hu
  have hj : p.high z < p.r := (sq_lt_sq₀ hp p.rad.le).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hv)
  refine Or.inr ⟨he,abs_lt.mpr ⟨by linarith only [hi,p.size],by linarith only [hj]⟩,?_⟩
  intro hk
  exact abs_lt.mpr ⟨by linarith only [hi,p.thin,p.gap],
    by linarith only [p.upper_band hv hk]⟩

theorem strip (hz : z ∈ p.plan.support) (hj : z ∉ p.plan.joint)
    (hl : |p.axisCut z| ≤ 2*p.ρ) : p.inward z ∨ p.outside z := by
  have ht := p.above_hole hz hj
  rcases hz with (hz|hz)|hz
  · exact .inl (p.pocket_strip (.inl hz.1) hl)
  · exact .inl (p.pocket_strip (.inr hz.1) hl)
  rcases hz.1 with he|he
  · exact p.disk_strip he ht hl
  exact .inl (p.pocket_strip he.1 hl)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
