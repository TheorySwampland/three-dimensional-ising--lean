module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Vertical
public import UniqueCFT.Lattice.Curve.Flex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometry of a secondary cut in the exterior. A flared region
around the old observation and two tangent disks determines the
opening. The two local frames both send the positive side to the
left arm of a straight contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve

def center (p : Track) (q : ℝ) (j : Bool) : ℂ :=
  if j then ⟨0,-p.ρ-q⟩ else ⟨0,q⟩

def pad (p : Track) (q : ℝ) (j : Bool) := ball (center p q j) q

def joint (p : Track) (q : ℝ) := pad p q false ∪ pad p q true

def rim (p : Track) (q : ℝ) := sphere (center p q false) q ∪ sphere (center p q true) q

def core (p : Track) (q : ℝ) :=
  {z : ℂ | |z.re| < 10*p.ρ+q ∧
    |z.im+p.ρ/2| < max (p.ρ/2+q) (p.ρ/4+q/2+64*|z.re|)}

def room (p : Track) (q : ℝ) := core p q ∪ joint p q

def go (p : Track) (q : ℝ) (j : Bool) := Curve.frame (-1) (-(center p q j))

def arm (p : Track) (q : ℝ) (i j : Bool) := go p q j ⁻¹'
  (if i then rightArm q (3*q) else leftArm q (3*q))

def margin (p : Track) (q : ℝ) := min (q/64) (q^2/(128*p.s))

theorem margin_pos (p : Track) {q : ℝ} (hq : 0 < q) : 0 < margin p q := by
  have hs := p.rad.trans_le p.upper
  unfold margin
  positivity

theorem margin_small (p : Track) (q : ℝ) : 64*margin p q ≤ q := by
  have hm : margin p q ≤ q/64 := min_le_left _ _
  linarith only [hm]

variable {p : Track} {B U V : Set ℂ} {q : ℝ} {i j : Bool} {z : ℂ}

def line (_h : Vertical p B U V) (q : ℝ) (hq : 0 < q) : LineCut where
  B := (closure (U ∪ B ∪ V))ᶜ
  U := U
  V := V
  hole := (room p q)ᶜ
  x := Complex.re
  count := 2
  base k := pad p q (ArcLoop.Reverse.tag k)
  piece i k := arm p q i (ArcLoop.Reverse.tag k)
  seam := rim p q
  ρ := q
  δ := margin p q
  R := 1024*p.ρ
  positive := margin_pos p hq
  radius := mul_pos (by norm_num) p.size
  small := by linarith only [margin_small p q,hq]
  lip z w := by rw [← Complex.sub_re,dist_eq_norm]; exact Complex.abs_re_le_norm _

theorem joint_eq (h : Vertical p B U V) (hq : 0 < q) : (h.line q hq).joint = joint p q :=
  ArcLoop.Reverse.collect_pair (pad p q)

theorem ends_eq (h : Vertical p B U V) (hq : 0 < q) (i : Bool) :
    (h.line q hq).ends i = arm p q i false ∪ arm p q i true :=
  ArcLoop.Reverse.collect_pair (arm p q i)

theorem center_re (p : Track) (q : ℝ) (j : Bool) : (center p q j).re = 0 := by
  cases j <;> rfl

theorem go_eq (p : Track) (q : ℝ) (j : Bool) (z : ℂ) :
    go p q j z = center p q j - z := by
  rw [go,Curve.frame,rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul]
  ring

theorem go_re (p : Track) (q : ℝ) (j : Bool) (z : ℂ) : (go p q j z).re = -z.re := by
  rw [go_eq,Complex.sub_re,center_re,zero_sub]

theorem go_norm (p : Track) (q : ℝ) (j : Bool) (z : ℂ) :
    ‖go p q j z‖ = dist z (center p q j) := by
  rw [go_eq,dist_comm,dist_eq_norm]

theorem go_disk (p : Track) (q : ℝ) (j : Bool) : go p q j ⁻¹' ball 0 q = pad p q j := by
  ext z
  rw [mem_preimage,mem_ball,dist_zero_right,go_norm]
  rfl

theorem core_open (p : Track) (q : ℝ) : IsOpen (core p q) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.add continuous_const).abs
      (continuous_const.max (continuous_const.add (continuous_const.mul Complex.continuous_re.abs))))

theorem room_open (p : Track) (q : ℝ) : IsOpen (room p q) :=
  (core_open _ _).union (isOpen_ball.union isOpen_ball)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
