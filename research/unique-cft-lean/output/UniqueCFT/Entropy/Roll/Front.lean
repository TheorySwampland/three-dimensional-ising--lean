module

public import UniqueCFT.Entropy.Roll.FrontCompare
public import UniqueCFT.Geometry.Roll.ExteriorUniform
import Mathlib.Analysis.Real.Pi.Bounds

/-! A pair of normalized readings on the physical disk, at the full
length with fixed radius and at a shorter length with growing radius.
The comparison is on the original mesh and is uniform in the cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Real Set Metric Geometry.Roll

variable {S : Finset Site → ℝ} {M d k κ x ψ N R r ℓ β u : ℝ}

theorem orbit_ratio (hR : R ∈ Icc (7/8) (9/8)) (hr : r ∈ Icc (7/8) (9/8)) :
    (R+r)/r ∈ Icc (3/2) 3 := by
  have hp : 0 < r := by linarith only [hr.1]
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [hR.1,hR.2,hr.1,hr.2]

theorem front_reading (h : StripEntropy S M) (hn : 0 < N) (hR : R ∈ Icc (7/8) (9/8))
    (hr : r ∈ Icc (7/8) (9/8)) (hd : d = (R+r)/r)
    (hp : ψ ∈ Icc (3*π/8) (π/2)) (hx : x ∈ Ioc 0 (1/32))
    (hk : 0 < k) (hu : u ∈ Ioc 0 1) (hκ : κ ∈ Ioc 0 (k*u)) (hβ : β ∈ Icc 0 κ)
    (hℓ : ℓ ∈ Icc 0 (1/8)) (he : k+ℓ/r ≤ x/2)
    (hv : g (-x) '' rear d ψ ⊆ sweep d (ψ-ℓ/(R+r))) :
    Curve.reading S (N*r) (ball 0 1) (front d 0 (ℓ/r)) (g (-x) '' rear d ψ) ≤
      Curve.reading S (N*r) (ball 0 1) (front d k (u*(ℓ/r))) (g (-x) '' rear d ψ) +
        ∫ s in (0:ℝ)..((1-u)*ℓ), interior S N (R-κ*s) (r+κ*s) ψ β := by
  have hr' : 0 < r := by linarith only [hr.1]
  have hD : 0 < R+r := by linarith only [hr.1,hR.1]
  have hd' : d ∈ Icc (3/2) 3 := hd.symm ▸ orbit_ratio hR hr
  have hp' : ψ ≤ 2*π/3 := by linarith only [hp.2,pi_pos]
  have hℓ' := div_nonneg hℓ.1 hr'.le
  have hk' : k ≤ 1 := by linarith only [hℓ',he,hx.2]
  have hm := div_nonneg hℓ.1 hD.le
  have hw := mul_le_of_le_one_left hℓ.1 (sub_le_self (1:ℝ) hu.1.le)
  have hw' := mul_nonneg (sub_nonneg.mpr hu.2) hℓ.1
  have hb := mul_le_of_le_one_left hw' ((hκ.2.trans (mul_le_of_le_one_right hk.le hu.2)).trans hk')
  have hg : r+κ*((1-u)*ℓ) ≤ 2*(R-κ*((1-u)*ℓ)) := by
    linarith only [hw,hb,hℓ.2,hr.2,hR.1]
  let a := ψ-ℓ/(R+r)
  let t := ψ-(1-u)*ℓ/(R+r)
  have ha : 0 ≤ a := by
    have hi := div_le_div_of_nonneg_left hℓ.1 hr' (show r ≤ R+r by linarith only [hR.1])
    unfold a
    linarith only [hi,hp.1,he,hk,hx.2,pi_gt_three]
  have hat : a ≤ t := sub_le_sub_left (div_le_div_of_nonneg_right hw hD.le) _
  have hkt : κ*(ψ-t) ≤ k*(t-a) := by
    have hl : ψ-t ≤ ℓ/(R+r) := by unfold t; rw [sub_sub_cancel]; exact div_le_div_of_nonneg_right hw hD.le
    have hem : t-a = u*(ℓ/(R+r)) := by unfold t a; ring
    rw [hem,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl hκ.1.le).trans (mul_le_mul_of_nonneg_right hκ.2 hm)
  have hf : d*(ψ-a) = ℓ/r := by unfold a; rw [hd,sub_sub_cancel]; field_simp
  have hs : d*(t-a) = u*(ℓ/r) := by
    rw [← hf]
    unfold t a
    ring
  have hv' := Front.window_rear hd' (by rw [abs_neg,abs_of_pos hx.1]; exact hx.2 : |-x| ≤ 1/32) ψ
  have ht := Front.compare h hn hr' hD hd ⟨hk.le,hk'⟩ hκ.1 hβ hw' hg hp.2 ha
    (show t = ψ-(1-u)*ℓ/(R+r) from rfl) hat hkt hv' hv (fun s hs' =>
      Front.placed_disjoint (mul_pos hn hr') hd' hp' hx hk.le (by
        have hl : 0 ≤ d := by linarith only [hd'.1]
        have hf' := mul_le_mul_of_nonneg_left (sub_le_sub_right hs'.2 a) hl
        linarith only [hf,hf',he]) _ _)
  rw [hf,hs] at ht
  exact ht

theorem front_range (hx : x ∈ Ioc 0 (1/32)) (hk : k < x/2) :
    ∃ δ > (0:ℝ), ∀ R ∈ Icc (7/8:ℝ) (9/8), ∀ r ∈ Icc (7/8:ℝ) (9/8),
      ∀ ψ ∈ Icc (3*π/8) (π/2), ∀ ℓ ∈ Icc (0:ℝ) δ, ℓ ≤ 1/8 ∧ k+ℓ/r ≤ x/2 ∧
        g (-x) '' rear ((R+r)/r) ψ ⊆ sweep ((R+r)/r) (ψ-ℓ/(R+r)) := by
  obtain ⟨δ,hδ,hv⟩ := inverse_rear_uniform
    (show x ∈ Ioo 0 (1/8) from ⟨hx.1,by linarith only [hx.2]⟩)
  have hh : 0 < x/2 - k := sub_pos.mpr hk
  refine ⟨min (1/8) (min δ ((x/2-k)*(7/8))),by positivity,?_⟩
  intro R hR r hr ψ hp ℓ hℓ
  obtain ⟨hl,hs⟩ := le_min_iff.mp hℓ.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  have hr' : 0 < r := by linarith only [hr.1]
  have hu : ℓ/r ≤ x/2-k := (div_le_iff₀ hr').mpr (h₂.trans (mul_le_mul_of_nonneg_left hr.1 hh.le))
  have hb : ℓ/(R+r) ≤ δ := (div_le_self hℓ.1 (by linarith only [hR.1,hr.1])).trans h₁
  exact ⟨hl,by linarith only [hu],(image_mono subset_closure).trans
    ((hv _ (orbit_ratio hR hr) ψ hp).trans (sweep_mono _ (sub_le_sub_left hb _)))⟩

end UniqueCFT.Entropy.Sweep.Roll
end
