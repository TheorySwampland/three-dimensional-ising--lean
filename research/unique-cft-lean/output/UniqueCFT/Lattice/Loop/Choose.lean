module

public import UniqueCFT.Lattice.Loop.ForceParameter
public import UniqueCFT.Lattice.Inner.Polygon.FarArm
public import UniqueCFT.Lattice.Inner.Crown.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing the angular parameters

The reserve and the power are fixed before evaluating the polygon
budget. Its constant can be very large. Only the final aperture is
shrunk to absorb that constant, after both transport speeds are fixed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Filter Set Real FiniteArm Entropy.Sweep QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {α p C η E c D K A H X B : ℝ}

theorem force_restrict (h : ForceControl (planeForce ν) E H) (he : 0 < η) (hs : η ≤ E) :
    ForceControl (planeForce ν) η H where
  positive := he
  constant := h.constant
  measurable := h.measurable
  mono R r hR hr := (h.mono R r hR hr).mono (Ioc_subset_Ioc_right hs)
  nonneg R r hR hr β hβ := h.nonneg R r hR hr β ⟨hβ.1,hβ.2.trans hs⟩
  upper R r hR hr β hβ := h.upper R r hR hr β ⟨hβ.1,hβ.2.trans hs⟩

theorem balance_restrict (h : Shoulder.Balance (planeEntropy ν) E) (he : 0 < η)
    (hs : η ≤ E) : Shoulder.Balance (planeEntropy ν) η := by
  have ht := planeStripEntropy ν
  refine ⟨he,hs.trans_lt h.angle,?_,?_,?_⟩
  · exact fun _ _ hR hr _ hβ =>
      h.integrable_left ht.submod ht.site hR hr ⟨hβ.1,hβ.2.trans hs⟩ ⟨he,hs⟩
  · exact fun _ _ hR hr _ hβ =>
      h.integrable_right ht.submod ht.site hR hr ⟨he,hs⟩ ⟨hβ.1,hβ.2.trans hs⟩
  exact fun _ _ hR hr β hβ γ hγ =>
    h.same _ _ hR hr β ⟨hβ.1,hβ.2.trans hs⟩ γ ⟨hγ.1,hγ.2.trans hs⟩

theorem small_power (C : ℝ) :
    ∃ p : ℝ, 0 < p ∧ 192*p ≤ 1/4 ∧ C*(p+p) ≤ 1/2 := by
  have h : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := h.const_mul 192
  have h₂ := (h.add h).const_mul C
  simp only [zero_add,mul_zero] at h₁ h₂
  obtain ⟨p,hp,hp₁,hp₂⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin) |>.and
    ((h₁.eventually_le_const (by norm_num : (0:ℝ) < 1/4)).and
      (h₂.eventually_le_const (by norm_num : (0:ℝ) < 1/2)))).exists
  exact ⟨p,hp,hp₁,hp₂⟩

theorem small_aperture (hp : 0 < p) (hE : 0 < E) (X B : ℝ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ E ∧ e ^ (1/12 : ℝ) ≤ p ∧ X * e ^ (1/32 : ℝ) * B ≤ π := by
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := h.rpow_const (p := 1/12) (Or.inr (by norm_num))
  have h₂ := ((h.rpow_const (p := 1/32) (Or.inr (by norm_num))).const_mul X).mul_const B
  rw [zero_rpow (by norm_num : (1/12:ℝ) ≠ 0)] at h₁
  rw [zero_rpow (by norm_num : (1/32:ℝ) ≠ 0), mul_zero,zero_mul] at h₂
  exact (((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin)).and
    ((h.eventually_le_const hE).and ((h₁.eventually_le_const hp).and
      (h₂.eventually_le_const pi_pos)))).exists

theorem small_speed (P : AngularProfile) (c K : ℝ) :
    ∃ v d : ℝ, 0 < v ∧ 0 < d ∧ d + v * workPrice P ≤ π ∧
      d + v * capPrice c (angularCap P K) ≤ 2 * capConstant P := by
  let d := min (π/2) (capConstant P)
  have hd : 0 < d := lt_min pi_div_two_pos (capConstant_pos P)
  have h : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := (h.mul_const (workPrice P)).const_add d
  have h₂ := (h.mul_const (capPrice c (angularCap P K))).const_add d
  simp only [zero_mul,add_zero] at h₁ h₂
  obtain ⟨v,hv,hu,hw⟩ := (((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin)).and
    ((h₁.eventually_le_const ((min_le_left _ _).trans_lt (half_lt_self pi_pos))).and
      (h₂.eventually_le_const ((min_le_right _ _).trans_lt
        (by linarith only [capConstant_pos P] : capConstant P < 2 * capConstant P))))).exists
  exact ⟨v,d,hv,hd,hu,hw⟩

theorem FarArmBound.choose_polygon (h : FarArmBound ν α E c D K A)
    (hα : 0 < α) (ha : α ≤ 1/8) (hE : 0 < E)
    (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ p C η B δ L : ℝ, Reserve p C η ∧ p ≤ 1/12 ∧ freeCost K c + 2 ≤ C ∧
      0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p (1/4) B ∧ PolygonLoss ν α p C η δ L := by
  let C := freeCost K c + 2
  have hC : 0 ≤ C := by unfold C freeCost; positivity
  obtain ⟨p,hp,hp₁,hp₂⟩ := small_power C
  obtain ⟨η,hη,hη₁,hη₂,_⟩ := small_aperture hp (by norm_num : (0:ℝ) < 1/2) 0 0
  have hr : Reserve p C η :=
    ⟨hp,hC,hη,by linarith only [hη₁],
      (mul_le_mul_of_nonneg_left (add_le_add_right hη₂ p) hC).trans hp₂⟩
  obtain ⟨H,hH,hs⟩ := exists_seam_budget ν hα ha
  have ht : PolygonRange α p (1/4) 10 H (π/4) :=
    ⟨hα,by norm_num,by norm_num,hp.le,by linarith only [hp₁],by norm_num,hH,by positivity⟩
  obtain ⟨B,δ,L,hB,hδ,hL,hm,hl⟩ := h.polygon_bounds hE hc hc' hD hK hA hs ht ha
    le_rfl (by linarith only [pi_pos]) hr
  exact ⟨p,C,η,B,δ,L,hr,by linarith only [hp₁],le_rfl,hB,hδ,hL,hm,hl⟩

end UniqueCFT.Selection.Loop
end
