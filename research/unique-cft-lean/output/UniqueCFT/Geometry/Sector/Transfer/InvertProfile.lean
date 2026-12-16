module

public import UniqueCFT.Geometry.Sector.Transfer.Flatten
public import UniqueCFT.Geometry.Sector.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Under the projective change of frame the two parabolas become
equal-curvature parabolas centered at opposite coordinates. The
perturbation admits a formula continuous through the missing direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge

variable {z : ℝ} {A B C D : Profile}

theorem FrameChange.inf (h : FrameChange z A B) (k : FrameChange z C D) :
    FrameChange z (A ⊓ C) (B ⊓ D) :=
  ⟨h.source.min k.source, h.target.min k.target, fun r hr => by
    rw [Pi.inf_apply, h.eq _ hr, k.eq _ hr, Pi.inf_apply]
    exact (mul_min_of_nonneg _ _ (sq_nonneg r)).symm⟩

theorem FrameChange.sub (h : FrameChange z A B) (k : FrameChange z C D) :
    FrameChange z (A - C) (B - D) :=
  ⟨h.source.sub k.source, h.target.sub k.target, fun r hr => by
    simp only [Pi.sub_apply, h.eq _ hr, k.eq _ hr, mul_sub]⟩

namespace Transfer.Panel

variable (p : Panel)

def inverseT := p.c + p.t * p.m^2
def inverseC := p.c * p.t / p.inverseT
def inverseZ := p.s * p.t * p.m / p.inverseT

def inverseQ (r : ℝ) := p.inverseT * r^2 - 2*p.t*p.m*(p.s*r) + p.t
def inverseR (r : ℝ) := p.inverseQ (-r)
def inversePair : Profile := p.inverseQ ⊓ p.inverseR
def inverseChange (r : ℝ) := p.t * max 0 (min (p.m*(p.s*r) - 1) 1)^2

theorem inverseT_pos : 0 < p.inverseT :=
  add_pos_of_pos_of_nonneg p.hc (mul_nonneg p.ht.le (sq_nonneg _))

theorem inverseC_pos : 0 < p.inverseC := div_pos (mul_pos p.hc p.ht) p.inverseT_pos

theorem inverseZ_eq : p.s * p.inverseZ = p.t * p.m / p.inverseT := by
  rcases p.hs with h|h <;> simp [inverseZ,h,neg_div]

theorem inverseQ_eq : p.inverseQ = parabola p.inverseT p.inverseZ p.inverseC := by
  have hT := p.inverseT_pos
  funext r
  rw [inverseQ, parabola, inverseZ, inverseC]
  field_simp
  rcases p.hs with h|h <;> rw [h, inverseT] <;> ring

theorem inverseQ_frame : FrameChange p.pivot p.Q p.inverseQ := by
  refine ⟨p.cont_Q, by unfold inverseQ; fun_prop, ?_⟩
  intro r hr
  rw [p.Q_eq, inverseQ, inverseT, u, pivot]
  field_simp
  rcases p.hs with h|h <;> rw [h] <;> ring

theorem inverseR_frame : FrameChange p.pivot p.R p.inverseR := by
  refine ⟨p.cont_R, by unfold inverseR inverseQ; fun_prop, ?_⟩
  intro r hr
  rw [p.R_eq, inverseR, inverseQ, inverseT, u, pivot]
  field_simp
  rcases p.hs with h|h <;> rw [h] <;> ring

theorem inversePair_frame : FrameChange p.pivot p.pair p.inversePair :=
  p.inverseQ_frame.inf p.inverseR_frame

theorem inverseChange_zero {r : ℝ} (h : p.m * (p.s*r) ≤ 1) : p.inverseChange r = 0 := by
  rw [inverseChange, max_eq_left ((min_le_left ..).trans (sub_nonpos.mpr h))]
  simp

theorem inverseChange_frame : FrameChange p.pivot p.change p.inverseChange := by
  refine ⟨p.cont_change, by unfold inverseChange; fun_prop, ?_⟩
  intro r hr
  have hs : p.s ≠ 0 := by rcases p.hs with h|h <;> simp [h]
  have hq := mul_ne_zero hs hr
  have hu : p.u (p.pivot - 1/r) = p.m - 1/(p.s*r) := by
    rcases p.hs with h|h <;> rw [u,pivot,h] <;> field_simp <;> ring
  rcases lt_or_gt_of_ne hq with h|h
  · have hy : p.m ≤ p.u (p.pivot - 1/r) := by
      rw [hu]
      exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
        (div_nonpos_of_nonneg_of_nonpos zero_le_one h.le))
    rw [p.inverseChange_zero ((mul_nonpos_of_nonneg_of_nonpos p.hm.le h.le).trans zero_le_one),
      p.change_right hy, mul_zero]
  have he : (p.s*r) * max 0 (min (p.m - 1/(p.s*r)) (1/(p.s*r))) =
      max 0 (min (p.m*(p.s*r) - 1) 1) := by
    rw [mul_max_of_nonneg _ _ h.le, mul_min_of_nonneg _ _ h.le, mul_zero, mul_sub,
      mul_one_div_cancel hq, mul_comm _ p.m]
  rw [change, hu, sub_sub_cancel, inverseChange, ← he, mul_pow, mul_pow, p.sq, one_mul]
  ring

end Transfer.Panel
end UniqueCFT.Geometry.Sector
end
