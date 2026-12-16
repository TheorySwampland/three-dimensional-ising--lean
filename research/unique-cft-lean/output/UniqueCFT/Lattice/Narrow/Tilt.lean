module

public import UniqueCFT.Lattice.Narrow.RelativeCone
public import UniqueCFT.Lattice.Narrow.ConeShift
public import UniqueCFT.Geometry.Kelvin.Level
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A slight tilt into the open side of a straight classical edge
turns a relative cone into an ordinary cone for the quantum side.
This is used to control distance level sets near marked vertices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open Set Metric Geometry.Kelvin

variable {U W : Set ℂ} {q e n : ℂ} {l κ u : ℝ}

theorem tilt_axis (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hp : dot n e = 0)
    (hu : u ∈ Ioc (0:ℝ) (1/4)) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ‖v-e‖ ≤ 2*u ∧ u/2 ≤ dot n v := by
  let w := e + u • n
  have hw : ‖w-e‖ = u := by
    rw [show w-e = u • n by unfold w; abel,norm_smul,Real.norm_eq_abs,abs_of_pos hu.1,hn,mul_one]
  have hh := abs_norm_sub_norm_le w e
  rw [he,hw] at hh
  have hw' : 0 < ‖w‖ := by linarith only [(abs_le.mp hh).1,hu.2]
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖w‖⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw'),
      inv_mul_cancel₀ hw'.ne']
  have heq : ‖v-w‖ ≤ u := by
    have hh' : v-w = (1-‖w‖) • v := by
      rw [sub_smul,one_smul,show ‖w‖ • v = w from smul_inv_smul₀ hw'.ne' w]
    rw [hh',norm_smul,hv,mul_one,Real.norm_eq_abs,abs_sub_comm]
    exact hh
  refine ⟨v,hv,(norm_sub_le_norm_sub_add_norm_sub v w e).trans (by linarith),?_⟩
  have hd : dot n w = u := by
    rw [show w = e + u • n from rfl,dot_add,hp,dot_smul,dot_self,hn]
    ring
  rw [show v = ‖w‖⁻¹ • w from rfl,dot_smul,hd,inv_mul_eq_div,le_div_iff₀ hw']
  have hm : ‖w‖ ≤ 2 := by linarith only [(abs_le.mp hh).2,hu.2]
  linarith only [mul_le_mul_of_nonneg_left hm hu.1.le]

theorem RelativeCone.tilt (h : RelativeCone U W q l κ e)
    (ho : IsOpen U) (hd : Disjoint U W) (hn : ‖n‖ = 1) (hp : dot n e = 0)
    (hw : ∀ z ∈ ball q (4*l), z ∈ closure W ↔ dot n (z-q) ≤ 0) :
    ∃ r k v, InwardCone U q r k v := by
  have hl := h.radius
  have hk := h.width
  let u := min κ 1 / 4
  have hu : u ∈ Ioc (0:ℝ) (1/4) :=
    ⟨by unfold u; positivity,div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)⟩
  obtain ⟨v,hv,hv',hnv⟩ := tilt_axis h.unit hn hp hu
  refine ⟨l/8,u/2,v,InwardCone.of_dense (by positivity) (half_pos hu.1) hv ?_⟩
  rintro p ⟨hp,hq⟩ t ht z hz
  have hi : ball q l ⊆ ball q (4*l) := ball_subset_ball (by linarith)
  have hq' : p ∈ ball q (4*l) := ball_subset_ball (by linarith) hq
  have hz' := mem_ball.mp hz
  have hsub := InwardCone.step_region (κ := κ) hv hq ht
    (ball_subset_ball (mul_le_mul_of_nonneg_right (half_le_self hu.1.le) ht.1.le) hz)
  have hzW : z ∉ closure W := by
    have hpW : p ∉ closure W := fun he =>
      closure_minimal (show W ⊆ Uᶜ from disjoint_left.mp hd.symm) ho.isClosed_compl he hp
    have hdot := lt_of_not_ge (mt (hw p hq').mpr hpW)
    have hm := (neg_le_abs _).trans (dot_bound n (z-(p+t • v)))
    rw [hn,one_mul,← dist_eq_norm,dot_sub,dot_add,dot_smul] at hm
    rw [dot_sub] at hdot
    rw [hw _ (hi hsub),dot_sub]
    linarith only [hdot,hm,hz',mul_le_mul_of_nonneg_left hnv ht.1.le]
  have hzU : z ∈ closure (U ∪ W) := by
    apply h.slide p ⟨subset_closure hp,hq'⟩ t ⟨ht.1,by linarith [ht.2]⟩
    rw [mem_ball]
    apply (dist_triangle z (p+t • v) (p+t • e)).trans_lt
    rw [dist_add_left,dist_eq_norm (t • v) (t • e),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    have hle : 4*u ≤ κ := by unfold u; linarith only [min_le_left κ (1:ℝ)]
    linarith only [hz',mul_le_mul_of_nonneg_left hv' ht.1.le,
      mul_le_mul_of_nonneg_right hle ht.1.le,mul_pos hu.1 ht.1]
  rw [closure_union] at hzU
  exact hzU.resolve_right hzW

end UniqueCFT.Narrow
end
