module

public import UniqueCFT.Entropy.Repair.Warp.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict and weak circular boundaries are interchangeable in the
orientation average. A tie in the moving order can occur only on one
of the two physical circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Real Metric Sweep Sweep.Anchor Geometry.RepairArc

variable {g : Bend} {r R s x β b ρ a N : ℝ} {z : ℂ}

def Clear (s x : ℝ) (z : ℂ) :=
  edge s z ≠ 0 ∧ edge x z ≠ 0

theorem Clear.scale (hc : Clear (N*s) (N*x) (N • z)) : Clear s x z := by
  refine ⟨fun h => hc.1 ?_,fun h => hc.2 ?_⟩
  · have hh : edge (N*s) (N • z) = N^2 * edge s z := by
      simp only [edge,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Complex.smul_im,smul_eq_mul]
      ring
    rw [hh,h,mul_zero]
  have hh : edge (N*x) (N • z) = N^2 * edge x z := by
    simp only [edge,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Complex.smul_im,smul_eq_mul]
    ring
  rw [hh,h,mul_zero]

namespace Section

variable (h : Section g r R s x β b ρ a)
include h

omit h in
theorem pivot : g.pivot z ≤ r ↔ (g.localAt r z).re ≤ 0 := by
  rw [Bend.local_pivot]
  exact sub_nonpos.symm.trans (by simpa only [zero_mul] using
    (mul_le_mul_iff_left₀ g.sine : (g.pivot z-r)*sin g.α ≤ 0*sin g.α ↔ g.pivot z-r ≤ 0).symm)

omit h in
theorem on_left :
    edge r (g.localAt r z) = dist z (pole r)^2-r^2 := by
  rw [edge_dist]
  exact congrArg (fun t : ℝ => t^2-r^2) (g.local_dist r z)

theorem on_right :
    edge (-R) (g.localAt r z) = dist (g.rev z) (pole R)^2-R^2 := by
  rw [←old_chart,reverse_edge h.sum,edge_dist]
  rfl

theorem front_of_old (ho : oldRegion r R (g.localAt r z)) : z ∈ g.front r := by
  simp only [oldRegion,←pivot (g := g) (r := r)] at ho
  split at ho
  next he =>
    rw [g.front_left he]
    rw [on_left,sub_neg,sq_lt_sq₀ dist_nonneg h.r_pos.le] at ho
    exact ho
  next he =>
    rw [g.front_right (lt_of_not_ge he),h.sum,add_sub_cancel_right]
    rw [h.on_right,sub_pos,sq_lt_sq₀ h.R_pos.le dist_nonneg] at ho
    exact ho.le

theorem old_of_front (hz : z ∈ g.zone) (hf : z ∈ g.front r)
    (hc : Clear s x (Geometry.RepairArc.chart s (theta r g.α) (bend z))) :
    oldRegion r R (g.localAt r z) := by
  simp only [oldRegion,←pivot (g := g) (r := r)]
  split
  next he =>
    rw [on_left,sub_neg,sq_lt_sq₀ dist_nonneg h.r_pos.le]
    exact (g.front_left he).mp hf
  next he =>
    have hh := (g.front_right (lt_of_not_ge he)).mp hf
    rw [h.sum,add_sub_cancel_right] at hh
    apply lt_of_le_of_ne _ (fun heq => hc.2 (h.large_zero hz heq.symm))
    rw [h.on_right,sub_nonneg]
    exact pow_le_pow_left₀ h.R_pos.le hh 2

theorem no_tie (hz : z ∈ g.active)
    (hc : Clear s x (Geometry.RepairArc.chart s (theta r g.α) (bend z))) : g.clock z ≠ r := by
  have hw : z ∈ g.zone := Or.inl (g.active_box hz)
  intro he
  rcases le_total (g.pivot z) r with hp|hp
  · apply hc.1 (h.small_zero hw ?_)
    have hs := (radiusAt_eq hz.1.2.2 h.r_pos).mp ((g.left hz.1 hp).2.mp he)
    rw [on_left,hs,sub_self]
  apply hc.2 (h.large_zero hw ?_)
  have hs := (radiusAt_eq (g.rev_core hz.1).2.2 (g.positive (g.opposite h.interval))).mp
    ((g.right hz.1 hp).2.mp he)
  rw [h.sum,add_sub_cancel_right] at hs
  rw [h.on_right,hs,sub_self]

theorem before (hz : z ∈ g.plate) (hc : Clear s x (Geometry.RepairArc.chart s (theta r g.α) (bend z))) :
    oldRegion r R (g.localAt r z) :=
  h.old_of_front (Or.inl hz.1) (g.plate_front h.interval hz) hc

theorem after (hz : g.rev z ∈ g.plate ∪ BackPlace.patch g) :
    ¬oldRegion r R (g.localAt r z) := by
  intro ho
  have hf := h.front_of_old ho
  rcases hz with hz|hz
  · have he := g.plate_front (g.opposite h.interval) hz
    by_cases hp : g.pivot z = r
    · have ha := (g.front_left hp.le).mp hf
      have hb := (g.front_left (show g.pivot (g.rev z) ≤ g.T-r by
        rw [Bend.pivot_rev,hp])).mp he
      exact (g.apart (g.positive (g.opposite h.interval)) ha).not_ge hb.le
    exact (g.front_rev hp).mp hf he
  have hx := excludes hz h.interval (by rw [h.sum,add_sub_cancel_right]; linarith only [h.large.1])
  rw [Layout.rev_rev] at hx
  exact hx hf

theorem active_tip {φ : ℝ} (hφ : φ ∈ Ioo 0 (2*β)) :
    g.tip r φ ∈ g.active \ g.flip (BackPlace.patch g) ∧ g.clock (g.tip r φ) = r := by
  have hφ' : φ ∈ Ioo (0:ℝ) (4*β/2) := ⟨hφ.1,by linarith only [hφ.2]⟩
  have hz := h.control.opening.tip_active h.interval hφ'
  have he := h.control.opening.tip_clock h.interval hφ'
  refine ⟨⟨hz,?_⟩,he⟩
  intro hv
  have hv' : g.rev (g.tip r φ) ∈ BackPlace.patch g := hv
  have hp : g.pivot (g.rev (g.tip r φ)) ≤ g.T-r :=
    (patch_pivot hv').trans (g.opposite h.interval).1.le
  have ht := (g.left (g.rev_core hz.1) hp).2.mp
    (show g.clock (g.rev (g.tip r φ)) = g.T-r by rw [g.clock_rev hz.1,he])
  have hd := (radiusAt_eq (g.rev_core hz.1).2.2 (g.positive (g.opposite h.interval))).mp ht
  exact hd.not_lt (pole_mono (by norm_num) hv'.2 (by
    rw [h.sum,add_sub_cancel_right]; linarith only [h.large.1]))

end Section
end UniqueCFT.Entropy.Repair.Warp
end
