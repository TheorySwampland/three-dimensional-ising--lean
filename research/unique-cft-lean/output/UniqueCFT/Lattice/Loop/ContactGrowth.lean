module

public import UniqueCFT.Lattice.Loop.ContactFlexRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Increase the bridge radius at the same speed as the swept radius.
The centers of the outer disks then stay fixed. At the concave ends
the auxiliary center moves eleven units for every ten units of radius,
enough for strict inclusion throughout the two-radius strip.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Board

open Set Metric Curve Reverse

variable {p q : Board} {z : ℂ} {o : Bool} {x y ρ σ : ℝ}

structure Growth (p q : Board) : Prop where
  angle : p.m = q.m
  rays : p.both = q.both
  outward : p.D-p.ρ = q.D-q.ρ
  inward : p.L+p.ρ = q.L+q.ρ
  increasing : p.ρ < q.ρ

private theorem inner_shift (hp : 0 < ρ) (hs : ρ < σ)
    (hx : |x| ≤ 2*ρ) (hy : 8*ρ ≤ y) (hd : (10*ρ)^2 ≤ x^2+y^2) :
    (10*σ)^2 < x^2+(y+11*(σ-ρ))^2 := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hu
  have hl : 19*ρ/2 < y := by
    by_contra! he
    linarith only [pow_le_pow_left₀ (by linarith only [hy,hp] : 0 ≤ y) he 2,
      hd,hu,sq_pos_of_pos hp]
  linarith only [hd,mul_lt_mul_of_pos_right hl (sub_pos.mpr hs),
    mul_pos hp (sub_pos.mpr hs),sq_nonneg (σ-ρ)]

def innerClosed (p : Board) (o : Bool) (z : ℂ) : Prop :=
  |height p.m o z - p.L| ≤ 4*p.ρ ∧
    (10*p.ρ)^2 ≤ side p.m z ^ 2 + (height p.m o z-(p.L+12*p.ρ)) ^ 2

theorem inner_closed (p : Board) (o : Bool) : IsClosed {z | p.innerClosed o z} := by
  have hx := (lines_side p.m).cont
  have hy := (lines_height p.m o).cont
  exact (isClosed_le (hy.sub continuous_const).abs continuous_const).inter
    (isClosed_le continuous_const ((hx.pow 2).add ((hy.sub continuous_const).pow 2)))

theorem inner_open (p : Board) (o : Bool) : IsOpen {z | p.innerBand o z} := by
  have hx := (lines_side p.m).cont
  have hy := (lines_height p.m o).cont
  exact (isOpen_lt (hy.sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_const ((hx.pow 2).add ((hy.sub continuous_const).pow 2)))

namespace Growth

variable (g : Growth p q)
include g

theorem active (ho : p.active o) : q.active o :=
  ho.imp_left (fun he => g.rays.symm.trans he)

theorem inner (hx : |side p.m z| ≤ 2*p.ρ) (hi : p.innerClosed o z) : q.innerBand o z := by
  unfold innerBand
  rw [← g.angle]
  have hh := abs_le.mp hi.1
  refine ⟨abs_lt.mpr ⟨by linarith only [hh.1,g.inward,g.increasing],
    by linarith only [hh.2,g.inward,g.increasing]⟩,?_⟩
  have he := hi.2
  rw [sub_sq_comm] at he
  have hu := inner_shift p.pos g.increasing hx
    (by linarith only [hh.2] : 8*p.ρ ≤ p.L+12*p.ρ-height p.m o z) he
  rw [sub_sq_comm,show q.L+12*q.ρ-height p.m o z =
    p.L+12*p.ρ-height p.m o z + 11*(q.ρ-p.ρ) by linarith only [g.inward]]
  exact hu

theorem outer (hz : z ∈ closure (outerBase p.m p.D p.ρ o)) :
    z ∈ outerBase q.m q.D q.ρ o := by
  have hc : Continuous (outerFrame p.m p.D p.ρ o) := (frame_isometry _ _).continuous
  have hi := hc.closure_preimage_subset _ hz
  rw [outerBase,outerFrame,← g.angle,← g.outward]
  exact closedBall_subset_ball g.increasing (closure_ball_subset_closedBall hi)

theorem inner_base (hx : |side p.m z| ≤ p.ρ/2) (hi : p.innerClosed o z)
    (hn : p.L ≤ ‖z‖) : z ∈ innerBase q.m q.L q.ρ o := by
  have ht := g.inner (by linarith only [hx,p.pos] : |side p.m z| ≤ 2*p.ρ) hi
  refine ⟨by rw [← g.angle]; linarith only [hx,g.increasing],ht.1,?_,ht.2⟩
  rw [height_sq]
  exact (sq_lt_sq₀ (by linarith only [q.lower]) (norm_nonneg _)).mpr
    (by linarith only [hn,g.inward,g.increasing])

theorem inner_base_closed (hz : z ∈ closure (innerBase p.m p.L p.ρ o)) :
    z ∈ innerBase q.m q.L q.ρ o := by
  apply g.inner_base
  · refine closure_minimal ?_ (isClosed_le (side_continuous p.m).abs continuous_const) hz
    exact fun _ hx => hx.1.le
  · refine closure_minimal ?_ (p.inner_closed o) hz
    exact fun _ hx => ⟨hx.2.1.le,hx.2.2.2.le⟩
  refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm) hz
  intro w hw
  have he := hw.2.2.1
  rw [height_sq] at he
  exact ((sq_lt_sq₀ (by linarith only [p.lower]) (norm_nonneg _)).mp he).le

theorem joint (hz : z ∈ closure p.tightRail.joint) : z ∈ q.tightRail.gate.inner.joint := by
  have he : p.tightRail.joint = ⋃ k ∈ (↑(Finset.range p.count) : Set ℕ), p.base k := by
    change collect p.base p.count = _
    simp only [collect,Finset.mem_coe,Finset.mem_range]
  rw [he,(Finset.range p.count).finite_toSet.closure_biUnion] at hz
  obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hz
  refine mem_iUnion₂.mpr ⟨k,?_,?_⟩
  · change k < q.count
    have he : p.count = q.count := by rw [count,count,g.rays]
    rw [← he]
    exact Finset.mem_range.mp hk
  rw [q.refined_base_eq,base]
  unfold base at hz
  split at hz
  · next hh => rw [ite_eq_left hh]; exact g.inner_base_closed hz
  next hh => rw [ite_eq_right hh]; exact g.outer hz

end Growth
end UniqueCFT.Entropy.Sweep.ArcLoop.Board
end
