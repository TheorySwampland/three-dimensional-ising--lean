module

public import UniqueCFT.Entropy.Repair.FreeLocal
import Mathlib.Tactic.Linarith

/-! At the original anchor the bent real part keeps its sign. A
point left of the aperture either stays sufficiently far left or
lies strictly in the old tangent cap, which the bend maps inward. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc
open Geometry.Collar.Chart Geometry.RepairRadius
open BackPlace (anchor radius Controls)

variable {g : Bend} {β b ρ : ℝ} {z u v : ℂ}

theorem free_near (hz : z ∈ free g ρ) :
    small (1/1000) ≤ dist z (pole (small (1/1000))) := by
  apply le_of_not_gt
  intro hl
  change z ∈ ball (pole (small (1/1000))) (small (1/1000)) at hl
  rw [← Bent.image_disk (by norm_num) le_rfl] at hl
  obtain ⟨w,hw,rfl⟩ := hl
  exact hz (.inl (.inr ⟨w,.inr hw,rfl⟩))

private theorem left_wake (h : Controls g β b ρ) (hg : Guard g ρ b)
    (hz : u ∈ Splice.free g ρ) (hx : u.re ≤ 0) (hd : divisor u ≠ 0)
    (he : small (1/1000) < dist (bend u) (pole (small (1/1000)))) :
    bend u ∈ wake (small (1/1000)) (bentWidth (1/1000) b) := by
  have hr : (0:ℝ) < 1/1000 := by norm_num
  have ht := above (Bent.pos hr) he
  have hi : (bend u).re ≤ 0 := by
    apply le_of_mul_le_mul_right _ (Bent.weight_pos hd)
    rw [zero_mul,Bent.real hd]
    exact hx
  have hb : 0 < bentWidth (1/1000) b := mul_pos h.aperture (by norm_num)
  refine ⟨ht,?_,lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (mul_nonpos_of_nonneg_of_nonpos hb.le (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos two_pos (Bent.pos hr)).le hi))) (gap_pos ht)⟩
  have hh : 2*small (1/1000)*u.im ≤ 4*10^7*‖u‖^2 := by
    rcases le_total u.im 0 with hy|hy
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos (Bent.pos hr)).le hy).trans
        (by positivity)
    have hu : small (1/1000) ≤ 4*ρ := by linarith only [h.reserve.1,Bent.small_le hr]
    linarith only [free_margin hg hz hx,mul_le_mul_of_nonneg_right hu hy]
  have hp := gap_pos ht
  rw [Bent.gap_eq] at hp
  have hv := mul_pos hp (Bent.weight_pos hd)
  rw [Bent.square hd] at hv
  apply lt_of_mul_lt_mul_right _ (Bent.weight_pos hd).le
  rw [Bent.height_eq,Bent.gap_eq,curvature,add_mul,mul_assoc (2*small (1/1000)),
    mul_assoc (10^8:ℝ),Bent.square hd,Bent.imag hd]
  linarith only [hh,hv,mul_pos (Bent.pos hr) hv]

private theorem left_retreat (hg : Guard g ρ b)
    (hz : u ∈ Splice.free g ρ) (hx : u.re ≤ 0) (hu : ‖u‖ ≤ 1)
    (hn : ‖g.rev u‖ < ρ/2) (hd : divisor u ≠ 0) :
    bend u - pole (small (1/1000)) ∈ retreat g (small (1/1000)) := by
  rcases lt_or_ge u.re (-g.d/4) with hl|hl
  · refine Or.inl ?_
    simp only [Complex.sub_re,pole,sub_zero]
    apply lt_of_mul_lt_mul_right _ (Bent.weight_pos hd).le
    rw [Bent.real hd]
    have hw : Bent.weight u ≤ 2 := by
      rw [Bent.weight_formula]
      have hh := (neg_le_abs _).trans ((Complex.abs_im_le_norm u).trans hu)
      linarith only [hh,pow_le_pow_left₀ (norm_nonneg u) hu 2]
    linarith only [hl,mul_le_mul_of_nonneg_left hw g.radius.le]
  obtain ⟨hh,he⟩ := inside_cap hg hz hl hx hn
  refine Or.inr (Or.inl ⟨?_,translated_cap.mpr ?_⟩)
  · simp only [Complex.sub_re,pole,sub_zero]
    apply lt_of_mul_lt_mul_right _ (Bent.weight_pos hd).le
    rw [zero_mul,Bent.real hd]
    exact hh
  exact pole_mono (Bent.pos g.total) ((Bent.disk_iff g.total hd).mpr he) (Bent.small_le g.total)

theorem on_first (h : Controls g β b ρ) (hg : Guard g ρ b)
    (hz : bend u ∈ free g ρ) (hx : u.re ≤ 0) (hu : ‖u‖ ≤ 1)
    (hn : ‖g.rev u‖ < ρ/2) :
    bend u ∈ refuge g (small (1/1000)) (bentWidth (1/1000) b) := by
  rcases (free_near hz).eq_or_lt with he|he
  · exact .inr he.symm
  have hd := divisor_ne (by linarith only [hu,Complex.im_le_norm u] : u.im < 3)
  have hf := unbent_free h hz
  exact .inl ⟨left_wake h hg hf hx hd he,left_retreat hg hf hx hu hn hd⟩

end UniqueCFT.Entropy.Repair.Warp
end

