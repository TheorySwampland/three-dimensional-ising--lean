module

public import StressTensor.Affine.Collision.Tool

/-! Projection estimates for a pair or a triple of arbitrary lattice
sites. The pair shell is centered at the first site. Repeated sites
require no separation hypothesis at unresolved scales. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

/-- The two small boxes sit in a single box centered at the first site.
For an unresolved pair we instead use the absolute bound two. -/
structure Inner (x y : Site) (t r : ℕ) : Prop where
  large : 4 ≤ r
  left : t ≤ r
  right : latticeRadius (y - x) + t ≤ r
  apart : t = 1 ∨ (4 ≤ t ∧ 2 * t ≤ latticeRadius (y - x))

/-- In the tiny branch all three effective radii are one. -/
def EvenRule (b : ℕ) (x y : Site) (t r s : ℕ) : Prop :=
  (t = 1 ∧ r = 1 ∧ s = 1) ∨ (Inner x y t r ∧ b * r ≤ s)

/-- Nested pair and triple projections with the second cover centered
at the first site. -/
structure CenteredRule (b : ℕ) (x y z : Site) (t r s U T : ℕ) : Prop where
  large : 4 ≤ U
  y_inside : latticeRadius (y - x) ≤ U
  z_inside : latticeRadius (z - x) + s ≤ U
  transfer : b * U ≤ T
  pair : (t = 1 ∧ r = 1 ∧ s = 1) ∨
    (Inner x y t r ∧ b * r ≤ s ∧ 2 * s ≤ latticeRadius (z - x))

/-- Three individual projections. An unresolved second and third site
use zero-radius boxes, even if their labels coincide. -/
structure RawRule (b : ℕ) (x y z : Site) (t s U T : ℕ) : Prop where
  large : 4 ≤ U
  y_inside : latticeRadius (y - x) + s ≤ U
  z_inside : latticeRadius (z - x) + s ≤ U
  transfer : b * U ≤ T
  split : (t = 1 ∧ s = 1) ∨
    (4 ≤ t ∧ t + s ≤ latticeRadius (y - x) ∧ t + s ≤ latticeRadius (z - x) ∧
      (s = 1 ∨ (0 < s ∧ 2 * s ≤ latticeRadius (z - y))))

variable {D : Finset Site} {ν : CriticalState} {x y z e : Site} {t r s U T : ℕ}

theorem pair_local (hr : 4 ≤ r) (hy : latticeRadius (y - x) ≤ r)
    (he : latticeRadius e ≤ 2) :
    SpinLocal (inside D x r) (pairStep D x y e) :=
  (step_local D x hr he).mul (spin_local D hy)

theorem fluct_local (hr : 4 ≤ r) (hy : latticeRadius (y - x) ≤ r)
    (he : latticeRadius e ≤ 2) :
    SpinLocal (inside D x r) (fluct D x y e) := by
  intro σ τ h
  rw [fluct, fluct, pair_local hr hy he σ τ h]

theorem fluctTriple_local (hr : 4 ≤ r) (hy : latticeRadius (y - x) ≤ r)
    (hz : latticeRadius (z - x) ≤ r) (he : latticeRadius e ≤ 2) :
    SpinLocal (inside D x r) (fluctTriple D x y z e) :=
  (fluct_local hr hy he).mul (spin_local D hz)

theorem raw_local (hr : 4 ≤ r) (hy : latticeRadius (y - x) ≤ r)
    (hz : latticeRadius (z - x) ≤ r) (he : latticeRadius e ≤ 2) :
    SpinLocal (inside D x r) (rawTriple D x y z e) :=
  (pair_local hr hy he).mul (spin_local D hz)

namespace Tool

variable (u : Tool ν)

theorem initial (h : Inner x y t r) (hD : translate x (box r) ⊆ D)
    (he : latticeRadius e ≤ 2) (σ : ↥D → Bool) :
    |predict D x r (pairStep D x y e) σ| ≤ u.pairCost t := by
  rcases h.apart with ht | ⟨ht, ha⟩
  · rw [ht]
    exact (predict_le (pair_two D x y e) σ).trans ((by norm_num : (2 : ℝ) ≤ 4).trans u.pair_one)
  have ht₀ : 0 < t := by omega
  rw [two_mul] at ha
  refine (predict_pair_le (step_local D x ht he) (spin_center_local D y t)
    (separated_of_dist D ha) (outer_mono h.left) (surface_outside D h.right)
    (u.step ((cube_mono h.left).trans hD) ht he)
    (u.center ((cube_subset h.right).trans hD) ht₀) σ).trans_eq ?_
  rw [Lattice.Collision.Transfer.pairCost, div_mul_eq_mul_div, ← sq, mul_pow,
    Real.sq_sqrt (density_pos ν ht₀).le]

theorem mean (h : Inner x y t r) (hD : translate x (box r) ⊆ D)
    (he : latticeRadius e ≤ 2) :
    |expectation D (pairStep D x y e)| ≤ u.pairCost t := by
  have ha := average_bounded (coupling (graph D)) 0 (u.initial h hD he)
  unfold predict at ha
  rw [average_project] at ha
  exact ha

theorem pair (h : Inner x y t r) (hs : u.b * r ≤ s) (hD : translate x (box s) ⊆ D)
    (he : latticeRadius e ≤ 2) (σ : ↥D → Bool) :
    |predict D x s (fluct D x y e) σ| ≤ u.C * (density ν s / density ν r) * u.pairCost t := by
  have hr := h.large
  have hy := h.right
  unfold fluct
  rw [predict_sub, predict_const]
  exact u.even (by omega) hs (pair_local hr (by omega) he) (pair_even D x y e)
    (u.initial h ((cube_mono (u.mono_radius hs)).trans hD) he) σ

theorem centered (h : CenteredRule u.b x y z t r s U T)
    (hD : translate x (box T) ⊆ D) (he : latticeRadius e ≤ 2) (σ : ↥D → Bool) :
    |predict D x T (fluctTriple D x y z e) σ| ≤
      u.C * Real.sqrt (density ν T / density ν U) *
        (u.C * (density ν s / density ν r) * u.pairCost t *
          (u.A * Real.sqrt (density ν s))) := by
  have hu := (cube_mono (u.mono_radius h.transfer)).trans hD
  have hz := h.z_inside
  have hU := h.large
  refine u.odd (by omega) h.transfer (fluctTriple_local hU h.y_inside (by omega) he)
    (fun τ => by simp only [fluctTriple, fluct, pair_even, spin_flip, mul_neg]) ?_ σ
  rcases h.pair with ⟨rfl, rfl, rfl⟩ | ⟨hp, hs, ha⟩
  · exact fun τ => (predict_le (fluctTriple_four D x y z e) τ).trans u.centered_one
  rw [two_mul] at ha
  have hrs := u.mono_radius hs
  have hsU : s ≤ U := by omega
  have hr := hp.large
  have hy := hp.right
  exact predict_pair_le (fluct_local (hr.trans hrs) (by omega) he) (spin_center_local D z s)
    (separated_of_dist D ha) (outer_mono hsU) (surface_outside D hz)
    (u.pair hp hs ((cube_mono hsU).trans hu) he)
    (u.center ((cube_subset hz).trans hu) (by omega))

theorem raw (h : RawRule u.b x y z t s U T) (hD : translate x (box T) ⊆ D)
    (he : latticeRadius e ≤ 2) (σ : ↥D → Bool) :
    |predict D x T (rawTriple D x y z e) σ| ≤
      u.C * Real.sqrt (density ν T / density ν U) *
        (u.A * Real.sqrt (density ν t) / (t : ℝ) * (u.A * Real.sqrt (density ν s)) *
          (u.A * Real.sqrt (density ν s))) := by
  have hu := (cube_mono (u.mono_radius h.transfer)).trans hD
  have hy := h.y_inside
  have hz := h.z_inside
  have hU := h.large
  refine u.odd (by omega) h.transfer (raw_local hU (by omega) (by omega) he)
    (rawTriple_odd _ _ _ _ _) ?_ σ
  rcases h.split with ⟨rfl, rfl⟩ | ⟨ht, hxy, hxz, hs⟩
  · exact fun τ => (predict_le (rawTriple_two D x y z e) τ).trans u.raw_one
  have htU : t ≤ U := by omega
  have hb := u.step ((cube_mono htU).trans hu) ht he
  rcases hs with rfl | ⟨hs, hyz⟩
  · have bound (a : Site) (τ : ↥D → Bool) :
        |predict D a 0 (spinAt D a) τ| ≤ u.A * Real.sqrt (density ν 1) :=
      (predict_le (spin_le D a) τ).trans ((by norm_num : (1 : ℝ) ≤ 4).trans u.atom)
    exact predict_triple_le (step_local D x ht he) (spin_center_local D y 0)
      (spin_center_local D z 0) (separated_of_dist D (by omega))
      (separated_of_dist D (by omega)) (separated_of_dist D (by omega))
      (outer_mono htU) (surface_outside D (by omega)) (surface_outside D (by omega))
      hb (bound _) (bound _)
  rw [two_mul] at hyz
  exact predict_triple_le (step_local D x ht he) (spin_center_local D y s)
    (spin_center_local D z s) (separated_of_dist D hxy) (separated_of_dist D hxz)
    (separated_of_dist D hyz) (outer_mono htU) (surface_outside D hy)
    (surface_outside D hz) hb (u.center ((cube_subset hy).trans hu) hs)
    (u.center ((cube_subset hz).trans hu) hs)

end Tool
end StressTensor.Affine.Collision
end
