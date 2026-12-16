module

public import UniqueCFT.Entropy.Inner.Reading
import Mathlib.Tactic.Linarith

/-! Pointwise entropy drop at a circular root when one arm is extended.
The angle ranges over the entire semicircle so no reflection hypothesis
is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

variable {S : Finset Site → ℝ} {P : Set ℂ} {b r s t u v θ : ℝ}

/-- Entropy drop for an extension of relative length v. -/
def capDrop (S : Finset Site → ℝ) (r v θ : ℝ) :=
  rootMean S r - frontDensity S r (capPoint r (v*r) θ)

/-- Angular density with the two Jacobian factors for a relative sweep. -/
def capCharge (S : Finset Site → ℝ) (r v θ : ℝ) :=
  r^2 * sin θ * capDrop S r v θ

theorem capPoint_add (r s t θ : ℝ) :
    (t : ℂ) + capPoint r s θ = capPoint r (s+t) θ := by
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    capPoint_re, capPoint_im, zero_add]
  ring

theorem frontDensity_zero (S : Finset Site → ℝ) (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) :
    frontDensity S r (capPoint r 0 θ) = rootMean S r := by
  let z := capPoint r 0 θ
  have ht : capTime r z = 0 := capTime_capPoint hr.le _ (Ioo_subset_Icc_self hθ)
  have hn : ‖z‖ = r := by
    simpa only [ht, Complex.ofReal_zero, sub_zero] using
      cap_center_norm (z := z) (abs_capPoint_im hr 0 hθ)
  have hz : (r : ℂ) * direction z = z := hn ▸ norm_mul_direction z
  rw [frontDensity, ← integral_root S r (direction z)]
  simp only [root, tangentSites, hz, rootSample, ht, z, tube_singleton, Complex.ofReal_zero]

theorem capPoint_notMem_left (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hθ : θ ∈ Ioo 0 π) :
    capPoint r s θ ∉ wing r (-u) 0 := by
  have hz : capPoint r s θ ∈ wing r 0 (s+1) := by
    rw [mem_right_wing, capTime_capPoint hr.le _ (Ioo_subset_Icc_self hθ)]
    exact ⟨abs_capPoint_im hr s hθ, hs, lt_add_one _⟩
  exact Set.disjoint_right.mp (wing_disjoint r hu (add_nonneg hs zero_le_one)) hz

/-- The entire opposite wing gives exactly the difference of two
entropy drops. -/
theorem probeDensity_wing (hb : SiteBound S b) (hr : 0 < r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hθ : θ ∈ Ioo 0 π) :
    probeDensity S (wing r (-(t*r)) 0) r (capPoint r (s*r) θ) =
      capDrop S r (s+t) θ - capDrop S r s θ := by
  have hz : 0 ≤ capTime r (capPoint r (s*r) θ) := by
    rw [capTime_capPoint hr.le _ (Ioo_subset_Icc_self hθ)]
    exact mul_nonneg hs hr.le
  rw [probeDensity, integral_rootedGain hb (mul_nonneg ht hr.le) hz,
    capPoint_add, capDrop, capDrop, add_mul]
  ring

/-- A fixed probe contained in the opposite arm costs at most the
angular drop available at this root. -/
theorem probeDensity_le_drop (h : Submodular S) (hb : SiteBound S b)
    (hP : Window P) (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : θ ∈ Ioo 0 π)
    (hp : P ⊆ wing r (-(t*r)) 0) :
    probeDensity S P r (capPoint r (s*r) θ) ≤
      capDrop S r (s+t) θ - capDrop S r s θ := by
  rw [← probeDensity_wing hb hr hs ht hθ]
  exact probeDensity_mono h hb hP (window_wing _ _ _) hp r
    (capPoint_notMem_left hr (mul_nonneg hs hr.le) (mul_nonneg ht hr.le) hθ)

theorem capDrop_zero (S : Finset Site → ℝ) (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) :
    capDrop S r 0 θ = 0 := by
  rw [capDrop, zero_mul, frontDensity_zero S hr hθ, sub_self]

theorem capDrop_mono (h : Submodular S) (hb : SiteBound S b) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) :
    MonotoneOn (fun v => capDrop S r v θ) (Ici 0) := by
  intro x hx y _ hxy
  have ht := sub_nonneg.mpr hxy
  have hm := probeDensity_nonneg h (window_wing _ _ _) r
    (capPoint_notMem_left hr (mul_nonneg hx hr.le) (mul_nonneg ht hr.le) hθ)
  rw [probeDensity_wing hb hr hx ht hθ, add_sub_cancel, sub_nonneg] at hm
  exact hm

theorem capDrop_nonneg (h : Submodular S) (hb : SiteBound S b) (hr : 0 < r)
    (hv : 0 ≤ v) (hθ : θ ∈ Ioo 0 π) : 0 ≤ capDrop S r v θ :=
  (capDrop_zero S hr hθ).symm.le.trans (capDrop_mono h hb hr hθ le_rfl hv hv)

end UniqueCFT.Entropy.Sweep.Inner
end
