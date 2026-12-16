module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Curve
public import UniqueCFT.Entropy.Splice.Inward.Slope
public import UniqueCFT.Lattice.Curve.Regular
import Mathlib.Tactic.Linarith

/-! The first cut has one inward station and one ordinary disk
contact. Removing a concentric inner disk gives the inward station
a second, strictly separated circular edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Curve Narrow

variable (p : Track) {z : ℂ}

def offset : ℂ := rotation p.axis (pole p.r) + Complex.mk 0 (p.r-p.ρ)
def localFrame := Curve.frame p.axis p.offset
def pad := p.localFrame ⁻¹' ball 0 p.ρ
def ring := p.localFrame ⁻¹' sphere 0 p.ρ
def finger (i : Bool) := p.localFrame ⁻¹'
  (if i then rightArm p.ρ (3*p.ρ) else leftArm p.ρ (3*p.ρ))

def hole := closedBall (pole p.r) (p.r-p.ρ) \ p.pad
def base (k : ℕ) := if k = 0 then p.core else p.pad
def piece (i : Bool) (k : ℕ) := if k = 0 then p.flank i else p.finger i

def plan : LineCut where
  B := p.center
  U := p.addition false
  V := p.addition true
  hole := p.hole
  x := p.axisCut
  count := 2
  base := p.base
  piece := p.piece
  seam := p.ring
  ρ := p.ρ
  δ := p.δ
  R := p.L+4*p.r
  positive := p.gap
  radius := by linarith only [p.outer,p.rad]
  small := by linarith only [p.thin,p.gap]
  lip := p.axis_lip

theorem frame_eq (z : ℂ) :
    p.localFrame z = p.place z - Complex.mk 0 (p.r-p.ρ) := by
  rw [localFrame,Curve.frame,place,map_sub,offset,sub_add_eq_sub_sub]

theorem frame_real (z : ℂ) : (p.localFrame z).re = -p.across z := by
  rw [p.frame_eq,Complex.sub_re,across,neg_neg,sub_zero]

theorem frame_imag (z : ℂ) : (p.localFrame z).im = p.high z - (p.r-p.ρ) := by
  rw [p.frame_eq,Complex.sub_im]
  rfl

theorem frame_sq (z : ℂ) :
    ‖p.localFrame z‖^2 = p.across z ^2 + (p.high z - (p.r-p.ρ))^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,p.frame_real,p.frame_imag,
    ← pow_two,← pow_two,neg_sq]

theorem joint_eq : p.plan.joint = p.core ∪ p.pad := by
  ext z
  change z ∈ collect p.base 2 ↔ _
  simp only [collect,mem_iUnion,mem_union]
  constructor
  · rintro ⟨k,hk,hz⟩
    exact (show k = 0 ∨ k = 1 by omega).elim
      (fun he => Or.inl (by subst k; exact hz)) (fun he => Or.inr (by subst k; exact hz))
  rintro (hz|hz)
  · exact ⟨0,by decide,hz⟩
  exact ⟨1,by decide,hz⟩

theorem ends_eq (i : Bool) : p.plan.ends i = p.flank i ∪ p.finger i := by
  ext z
  change z ∈ collect (p.piece i) 2 ↔ _
  simp only [collect,mem_iUnion,mem_union]
  constructor
  · rintro ⟨k,hk,hz⟩
    exact (show k = 0 ∨ k = 1 by omega).elim
      (fun he => Or.inl (by subst k; exact hz)) (fun he => Or.inr (by subst k; exact hz))
  rintro (hz|hz)
  · exact ⟨0,by decide,hz⟩
  exact ⟨1,by decide,hz⟩

theorem pad_inside (hz : z ∈ p.pad) : z ∈ disk p.r := by
  rw [pad,mem_preimage,mem_ball,dist_zero_right,p.frame_eq] at hz
  have ht := norm_le_norm_sub_add (p.place z) (Complex.mk 0 (p.r-p.ρ))
  have hh : ‖Complex.mk 0 (p.r-p.ρ)‖ ≤ p.r-p.ρ :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by
      dsimp only
      rw [abs_zero,zero_add,abs_of_nonneg (by linarith only [p.room,p.size])])
  change dist z (pole p.r) < p.r
  rw [← p.place_norm]
  linarith only [ht,hh,hz]

theorem middle : p.plan.joint ⊆ p.plan.B \ p.plan.hole := by
  rw [p.joint_eq]
  rintro z (hz|hz)
  · exact ⟨hz.1,fun ht => hz.2.2.2.not_ge ht.1⟩
  exact ⟨Or.inl (p.pad_inside hz),fun ht => ht.2 hz⟩

theorem hole_inside : p.plan.hole ⊆ p.plan.B := by
  intro z hz
  exact Or.inl ((show dist z (pole p.r) ≤ p.r-p.ρ from hz.1).trans_lt
    (sub_lt_self _ p.size))

theorem hole_deep : p.plan.gate.separated p.plan.hole (p.plan.U ∪ p.plan.B)ᶜ := by
  left
  intro z hz _
  have hm : dist z (pole p.r) ≤ p.r-p.ρ := hz.1
  have hp := dist_triangle z (pole p.r) 0
  rw [dist_zero_right,dist_zero_right] at hp
  have ht : ‖pole p.r‖ ≤ p.r := (Complex.norm_le_abs_re_add_abs_im _).trans (by
    simp only [pole,abs_zero,zero_add,abs_neg,abs_of_pos p.rad,le_refl])
  change ‖z‖ ≤ p.L+4*p.r ∧ _
  refine ⟨by linarith only [hm,hp,ht,p.size,p.outer,p.rad],?_⟩
  intro w hw _
  have hq : p.r ≤ dist w (pole p.r) := le_of_not_gt fun h₀ => hw (.inr (.inl h₀))
  have hu := dist_triangle w z (pole p.r)
  rw [dist_comm w z] at hu
  change p.δ ≤ dist z w
  linarith only [hu,hq,hm,p.thin,p.gap]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
