module

public import UniqueCFT.Lattice.Strip.Window.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Matching real and integer lattice scales.

Strict containment in physical coordinates is fixed before dilation.
It survives any two divergent mesh sequences with ratio tending to one,
simultaneously for all common rotations and displacements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep QFTModel.Ising3D

/-- Two choices of the number of lattice spacings per physical unit. -/
structure Matched (N K : ℕ → ℝ) : Prop where
  source : Tendsto N atTop atTop
  target : Tendsto K atTop atTop
  ratio : Tendsto (fun n => N n / K n) atTop (𝓝 1)

variable {N K : ℕ → ℝ}

theorem Matched.refl (hN : Tendsto N atTop atTop) : Matched N N := by
  refine ⟨hN, hN, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  exact (div_self hn.ne').symm

theorem Matched.symm (h : Matched N K) : Matched K N := by
  refine ⟨h.target, h.source, ?_⟩
  simpa only [inv_div, inv_one] using h.ratio.inv₀ one_ne_zero

/-- Flooring the number of lattice spacings does not change the ratio. -/
theorem Matched.floor (hN : Tendsto N atTop atTop) :
    Matched N (fun n => (⌊N n⌋₊ : ℝ)) := by
  let K := fun n => (⌊N n⌋₊ : ℝ)
  have hk : Tendsto K atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hN)
  have ht : Tendsto (fun n => 1 + 1 / K n) atTop (𝓝 1) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk).const_add 1
  refine ⟨hN, hk, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_⟩
  · filter_upwards [hN.eventually (eventually_ge_atTop 0),
      hk.eventually (eventually_gt_atTop 0)] with n hn hp
    exact (one_le_div hp).mpr (Nat.floor_le hn)
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hp
  rw [div_le_iff₀ hp, add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  exact (Nat.lt_floor_add_one (N n)).le

theorem Matched.mul_lt (h : Matched N K) {x y : ℝ} (hxy : x < y) :
    ∀ᶠ n in atTop, N n * x < K n * y := by
  have ht : Tendsto (fun n => N n / K n * x) atTop (𝓝 x) := by
    simpa only [one_mul] using h.ratio.mul_const x
  filter_upwards [h.target.eventually (eventually_gt_atTop 0), ht.eventually_lt_const hxy]
    with n hk hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ hk, mul_comm y] at hn
  exact hn

namespace Panels

variable {p q : Panels}

/-- A second margin is used to match the sampled and continuum windows. -/
def middle (p q : Panels) : Panels where
  x := (p.x + q.x) / 2
  y := (p.y + q.y) / 2
  depth := (p.depth + q.depth) / 2
  length := (p.length + q.length) / 2
  gap := (p.gap + q.gap) / 2
  depth_pos := half_pos (add_pos p.depth_pos q.depth_pos)
  length_pos := half_pos (add_pos p.length_pos q.length_pos)
  gap_pos := half_pos (add_pos p.gap_pos q.gap_pos)

theorem Inside.middle (h : p.Inside q) :
    p.Inside (p.middle q) ∧ (p.middle q).Inside q := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  simp only [Inside, Panels.middle]
  repeat' first | constructor | linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

theorem Inside.dilate (h : p.Inside q) (hm : Matched N K) :
    ∀ᶠ n in atTop, p.first (N n) ⊆ q.first (K n) ∧ p.second (N n) ⊆ q.second (K n) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  filter_upwards [hm.symm.mul_lt h₁, hm.mul_lt h₂, hm.symm.mul_lt h₃,
    hm.mul_lt h₄, hm.symm.mul_lt h₅, hm.mul_lt h₆] with n a b c d e f
  constructor
  · rintro z ⟨hl, hu, hl', hu'⟩
    exact ⟨c.trans hl, hu.trans d, a.trans hl', hu'.trans b⟩
  · rintro z ⟨hl, hu, hl', hu'⟩
    exact ⟨e.trans hl, hu.trans f, a.trans hl', hu'.trans b⟩

theorem Inside.cost_mono (h : p.Inside q) (ν : CriticalState) (hm : Matched N K) :
    ∀ᶠ n in atTop, ∀ ω, (p.sample ω (N n)).cost ν ≤ (q.sample ω (K n)).cost ν := by
  filter_upwards [h.dilate hm] with n hn
  intro ω
  exact (planeEntropy_submodular ν).cmi_mono
    (sites_mono (q.first_window _).bounded hn.1 ω)
    (sites_mono (q.second_window _).bounded hn.2 ω) (q.disjoint ω (K n))

/-- The canonical placement used in the averaged strip definition. -/
def standard (D L g : ℝ) (hD : 0 < D) (hL : 0 < L) (hg : 0 < g) : Panels :=
  ⟨0, 0, D, L, g, hD, hL, hg⟩

theorem standard_average (ν : CriticalState) {D L g : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hg : 0 < g) (s : ℝ) :
    (∫ ω, ((standard D L g hD hL hg).sample ω s).cost ν ∂Sweep.law) =
      stripMI (planeEntropy ν) (s * D) (s * L) (s * g) := by
  let u := standard D L g hD hL hg
  have ha : u.first s = band (-(s * D)) 0 (s * L) := by simp [u, standard, first, band]
  have hb : u.second s = band (s * g) (s * g + s * D) (s * L) := by
    simp [u, standard, second, band, mul_add]
  have hh := (Partition.sampleInfo_average (planeEntropy_empty ν)
    (u.first_window s) (u.second_window s)).2
  rw [ha, hb] at hh
  change (∫ ω, Partition.sampleInfo (planeEntropy ν) (u.first s) (u.second s) ω ∂Sweep.law) = _
  rw [ha, hb]
  exact hh

end Panels

end UniqueCFT.StripWindow
end
