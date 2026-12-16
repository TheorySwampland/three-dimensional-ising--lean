module

public import UniqueCFT.Lattice.Loop.ContactSeam
public import UniqueCFT.Lattice.Loop.ContactCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A conditioning region that is annular in a strip, and two bounded
wings away from that strip. The four possible local components are
ordered by radial ray, then by outer and inner radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric Curve

structure Board where
  d : ℝ
  r : ℝ
  m : ℝ
  ρ : ℝ
  both : Bool
  E : Set ℂ
  U : Set ℂ
  V : Set ℂ
  range : ContactRange d r
  track : Track d r m both E
  pos : 0 < ρ
  small : 200*ρ ≤ lineWidth
  first : ∀ z ∈ U, 2*ρ ≤ side m z ∧ ‖z‖ ≤ 18
  second : ∀ z ∈ V, side m z ≤ -(2*ρ) ∧ ‖z‖ ≤ 18
  left : Disjoint U E
  right : Disjoint V E

namespace Board

variable (p : Board)

def D := p.d+p.r
def L := p.d-p.r
def δ := p.ρ^2/200

theorem positive : 0 < p.δ := div_pos (sq_pos_of_pos p.pos) (by norm_num)
theorem tiny : 200*p.ρ ≤ 1/32 := p.small.trans lineWidth_le
theorem thin : 32*p.δ ≤ p.ρ := cut_price_small p.pos (by linarith only [p.tiny])
theorem lower : 1/8 ≤ p.L := p.range.inner
theorem upper : p.D ≤ 18 := by unfold D; linarith only [p.range.bound,p.range.upper]
theorem lower_le : p.L ≤ 12 := by unfold L; linarith only [p.range.bound,p.range.lower]
theorem step : p.L+1/2 ≤ p.D := by unfold L D; linarith only [p.range.lower]
theorem small_inner : 8*p.ρ ≤ p.L := by linarith only [p.tiny,p.lower]
theorem small_outer : 8*p.ρ ≤ p.D := by linarith only [p.small_inner,p.step]

def active (o : Bool) := p.both = true ∨ o = false

def count := if p.both then 4 else 2

def reverseRay (k : ℕ) := decide (2 ≤ k)
def inward (k : ℕ) := decide (k = 1 ∨ k = 3)

def base (k : ℕ) : Set ℂ :=
  if inward k then innerBase p.m p.L p.ρ (reverseRay k)
  else outerBase p.m p.D p.ρ (reverseRay k)

def piece (i : Bool) (k : ℕ) : Set ℂ :=
  if inward k then innerPiece p.m p.L p.ρ (reverseRay k) i
  else outerPiece p.m p.D p.ρ (reverseRay k) i

def innerBand (o : Bool) (z : ℂ) : Prop :=
  |height p.m o z - p.L| < 4*p.ρ ∧
    (10*p.ρ)^2 < side p.m z ^ 2 + (height p.m o z-(p.L+12*p.ρ)) ^ 2

def retained (z : ℂ) : Prop :=
  ∃ o, p.active o ∧
    (p.D-3*p.ρ/2 < height p.m o z ∨ z ∈ outerBase p.m p.D p.ρ o ∨ p.innerBand o z)

def hole := {z ∈ p.E | |side p.m z| < 2*p.ρ ∧ ¬p.retained z}

def rail : LineCut where
  B := p.E
  U := p.U
  V := p.V
  hole := p.hole
  x := side p.m
  count := p.count
  base := p.base
  piece := p.piece
  seam := portSeam p.m p.D p.ρ
  ρ := p.ρ
  δ := p.δ
  R := 20
  positive := p.positive
  radius := by norm_num
  small := p.thin
  lip := side_dist p.m

theorem count_le : p.count ≤ 4 := by
  unfold count
  split <;> decide

theorem active_ray {k : ℕ} (hk : k < p.count) : p.active (reverseRay k) := by
  by_cases h : p.both = true
  · exact Or.inl h
  rw [count,ite_eq_right h] at hk
  exact Or.inr (decide_eq_false (not_le.mpr hk))

theorem ray_index {o : Bool} (ho : p.active o) (i : Bool) :
    ∃ k < p.count, reverseRay k = o ∧ inward k = i := by
  cases o
  · have hc : 2 ≤ p.count := by unfold count; split <;> decide
    cases i
    · exact ⟨0,lt_of_lt_of_le (by decide) hc,rfl,rfl⟩
    exact ⟨1,hc,rfl,rfl⟩
  have he := ho.resolve_right (by decide)
  rw [count,ite_eq_left he]
  cases i
  · exact ⟨2,by decide,rfl,rfl⟩
  exact ⟨3,by decide,rfl,rfl⟩

theorem joint_cases {z : ℂ} (hz : z ∈ p.rail.joint) :
    ∃ o, p.active o ∧ (z ∈ outerBase p.m p.D p.ρ o ∨ z ∈ innerBase p.m p.L p.ρ o) := by
  obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hz
  refine ⟨reverseRay k,p.active_ray hk,?_⟩
  change z ∈ p.base k at hz
  unfold base at hz
  split at hz
  · exact Or.inr hz
  exact Or.inl hz

theorem in_joint {z : ℂ} {o : Bool} (ho : p.active o)
    (hz : z ∈ outerBase p.m p.D p.ρ o ∨ z ∈ innerBase p.m p.L p.ρ o) :
    z ∈ p.rail.joint := by
  rcases hz with hz|hz
  · obtain ⟨k,hk,he,hf⟩ := p.ray_index ho false
    refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
    change z ∈ p.base k
    simpa only [base,hf,he,Bool.false_eq_true,ite_false] using hz
  obtain ⟨k,hk,he,hf⟩ := p.ray_index ho true
  refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
  change z ∈ p.base k
  simpa only [base,hf,he,ite_true] using hz

theorem in_ends {i o : Bool} {z : ℂ} (ho : p.active o)
    (hz : z ∈ outerPiece p.m p.D p.ρ o i ∨ z ∈ innerPiece p.m p.L p.ρ o i) :
    z ∈ p.rail.ends i := by
  rcases hz with hz|hz
  · obtain ⟨k,hk,he,hf⟩ := p.ray_index ho false
    refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
    change z ∈ p.piece i k
    simpa only [piece,hf,he,Bool.false_eq_true,ite_false] using hz
  obtain ⟨k,hk,he,hf⟩ := p.ray_index ho true
  refine mem_iUnion₂.mpr ⟨k,hk,?_⟩
  change z ∈ p.piece i k
  simpa only [piece,hf,he,ite_true] using hz

end Board
end UniqueCFT.Entropy.Sweep.ArcLoop
end
