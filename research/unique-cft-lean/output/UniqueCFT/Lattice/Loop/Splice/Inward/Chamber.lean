module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Apron
public import UniqueCFT.Lattice.Curve.OuterReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Filling the rim of the original support leaves exactly the
region between two circular arcs in a short rectangle. Both exterior
wings of the second opening avoid this filled region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Narrow Curve

variable (p : Track) {z : ℂ}

def chamber :=
  {z : ℂ | |z.re| < p.ρ/2 ∧ |z.im| < 4*p.ρ ∧
    p.r-p.ρ < dist z (pole p.r) ∧ p.s < dist z (-pole p.s)}

def midpoint := pole (p.ρ/2)

theorem chamber_open : IsOpen p.chamber :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
      ((isOpen_lt continuous_const (continuous_id'.dist continuous_const)).inter
        (isOpen_lt continuous_const (continuous_id'.dist continuous_const))))

theorem chamber_small (hz : z ∈ p.chamber) : ‖z‖ < p.d :=
  (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    (by linarith only [hz.1,hz.2.1,p.tiny,p.size])

theorem chamber_apron (hz : z ∈ p.chamber) : z ∈ apron p.s p.d :=
  ⟨mem_ball_zero_iff.mpr (p.chamber_small hz),fun hh => hz.2.2.2.not_ge (mem_closedBall.mp hh)⟩

theorem core_chamber : p.core ⊆ p.chamber := by
  rintro z ⟨hz,hx,hy,hd⟩
  refine ⟨hx,hy,hd,?_⟩
  rcases hz with hz|hz
  · have hi := (pole_below (z := z) (r := p.r) hz).2.2
    have hs := p.rad.trans_le p.upper
    rw [← sq_lt_sq₀ hs.le dist_nonneg,← sub_pos,upper_sq]
    linarith only [mul_neg_of_pos_of_neg hs hi,sq_nonneg z.re,sq_nonneg z.im]
  exact lt_of_not_ge (mt mem_closedBall.mpr hz.2.2)

theorem chamber_seam : OffSeam p.core p.chamber := by
  refine ⟨rim p.r,CurveCover.sphere _ _,fun z h => ⟨fun hz => p.core_chamber hz,fun hz => ?_⟩⟩
  exact ⟨p.apron_center (p.chamber_apron hz) h,hz.1,hz.2.1,hz.2.2.1⟩

theorem flank_away (i : Bool) : p.flank i ⊆ p.chamberᶜ := by
  intro z hz hw
  exact (p.flank_pocket i hz hw.1).2 (subset_closure (p.chamber_apron hw))

theorem axis_in_chamber (hx : z.re = 0) (hl : -p.ρ < z.im) (hu : z.im < 0) :
    z ∈ p.chamber := by
  refine ⟨by rw [hx,abs_zero]; exact half_pos p.size,
    abs_lt.mpr ⟨by linarith only [hl,p.size],by linarith only [hu,p.size]⟩,?_,?_⟩
  · rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (Complex.im_le_norm _)
    rw [Complex.sub_im,pole]
    dsimp
    linarith only [hl]
  rw [dist_eq_norm]
  refine lt_of_lt_of_le ?_ ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
  rw [Complex.sub_im,Complex.neg_im,pole]
  dsimp
  linarith only [hu]

theorem chamber_nonempty : p.chamber.Nonempty :=
  ⟨p.midpoint,p.axis_in_chamber rfl (by change -p.ρ < -(p.ρ/2); linarith only [p.size])
    (neg_neg_of_pos (half_pos p.size))⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
