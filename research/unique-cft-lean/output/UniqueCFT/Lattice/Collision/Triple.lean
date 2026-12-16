module

public import UniqueCFT.Lattice.Collision.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-point estimates on separated shells

When the first pair is isolated, project the centered pair and the
third spin on two separated shells. Otherwise project the three spins
on three small shells, with the difference taken only on the first.
Both initial predictions are odd, so the outer shell contributes a
single square root of the density ratio.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit Mixing Contact

/-- The third spin multiplied by the centered pair observable. -/
def centeredTriple (D : Finset Site) (x y z e : Site) (σ : ↥D → Bool) : ℝ :=
  centered D x y e σ * spinAt D z σ

/-- The three-point difference without a subtraction. -/
def rawTriple (D : Finset Site) (x y z e : Site) (σ : ↥D → Bool) : ℝ :=
  pairStep D x y e σ * spinAt D z σ

variable {D : Finset Site} {ν : CriticalState} {x y z e o : Site} {t s r U R : ℕ}

theorem centered_local (h : PairBox x y o t r) (he : latticeRadius e ≤ 2) :
    SpinLocal (inside D o r) (centered D x y e) := by
  intro σ τ hστ
  rw [centered, centered, h.pair_local D he σ τ hστ]

theorem centeredTriple_odd (D : Finset Site) (x y z e : Site) (σ : ↥D → Bool) :
    centeredTriple D x y z e (fun v => !σ v) = -centeredTriple D x y z e σ := by
  simp only [centeredTriple, centered, pair_even, spin_flip, mul_neg]

theorem rawTriple_odd (D : Finset Site) (x y z e : Site) (σ : ↥D → Bool) :
    rawTriple D x y z e (fun v => !σ v) = -rawTriple D x y z e σ := by
  simp only [rawTriple, pair_even, spin_flip, mul_neg]

theorem spin_center_local (D : Finset Site) (x : Site) (t : ℕ) :
    SpinLocal (inside D x t) (spinAt D x) :=
  spin_local _ (by simp [latticeRadius])

theorem cube_mono {t U : ℕ} (ht : t ≤ U) : translate o (box t) ⊆ translate o (box U) :=
  fun _ h => mem_cube.mpr ((mem_cube.mp h).trans ht)

theorem outer_mono {t U : ℕ} (ht : t ≤ U) : surface D o U ⊆ outside D o t :=
  (surface_subset_outside D o U).trans (outside_anti D o t ht)

namespace Transfer

variable (u : Transfer ν)

theorem mono_radius {r R : ℕ} (h : u.b * r ≤ R) : r ≤ R :=
  (Nat.le_mul_of_pos_left r (by have := u.large; omega : 0 < u.b)).trans h

/-- The first line of the triple estimate, with the pair subtraction. -/
theorem centered_triple (h : PairBox x y o t r) (hD : translate o (box R) ⊆ D)
    (he : latticeRadius e ≤ 2) (hs : u.b * r ≤ s) (ha : 2 * s ≤ latticeRadius (z - o))
    (hz : latticeRadius (z - o) + s ≤ U) (hR : u.b * U ≤ R) (σ : ↥D → Bool) :
    |predict D o R (centeredTriple D x y z e) σ| ≤
      u.C * Real.sqrt (density ν R / density ν U) *
        (u.C * (density ν s / density ν r) * u.pairCost t *
          (u.A * Real.sqrt (density ν s))) := by
  have hrs := u.mono_radius hs
  have hUR := u.mono_radius hR
  have hu : s ≤ U := (Nat.le_add_left _ _).trans hz
  have hs₀ : 0 < s := by have := h.large; have := h.left; omega
  have hU := (cube_mono hUR).trans hD
  have hsz : latticeRadius (z - o) ≤ U := (Nat.le_add_right _ _).trans hz
  have hl : SpinLocal (inside D o U) (centeredTriple D x y z e) :=
    (centered_local (h.mono (hrs.trans hu)) he).mul (spin_local D hsz)
  refine u.odd (hs₀.trans_le hu) hR hl (centeredTriple_odd _ _ _ _ _) ?_ σ
  have hsep : s + s ≤ latticeRadius (z - o) := by rwa [← two_mul]
  exact predict_pair_le (centered_local (h.mono hrs) he) (spin_center_local D z s)
    (separated_of_dist D hsep) (outer_mono hu) (surface_outside D hz)
    (u.centered_pair h ((cube_mono hu).trans hU) he hs)
    (u.center ((cube_subset hz).trans hU) hs₀)

/-- The second line, where the third point obstructs pair isolation.
The second and third small boxes may be much smaller than the first. -/
theorem raw_triple (hD : translate x (box R) ⊆ D) (he : latticeRadius e ≤ 2)
    (ht : 4 ≤ t) (hs : 0 < s) (hxy : t + s ≤ latticeRadius (y - x))
    (hxz : t + s ≤ latticeRadius (z - x)) (hyz : 2 * s ≤ latticeRadius (z - y))
    (hy : latticeRadius (y - x) + s ≤ U) (hz : latticeRadius (z - x) + s ≤ U)
    (hR : u.b * U ≤ R) (σ : ↥D → Bool) :
    |predict D x R (rawTriple D x y z e) σ| ≤
      u.C * Real.sqrt (density ν R / density ν U) *
        (u.A * Real.sqrt (density ν t) / (t : ℝ) *
          (u.A * Real.sqrt (density ν s)) * (u.A * Real.sqrt (density ν s))) := by
  have hU := (cube_mono (u.mono_radius hR)).trans hD
  have htU : t ≤ U := by omega
  have hl : SpinLocal (inside D x U) (rawTriple D x y z e) :=
    ((step_local D x (ht.trans htU) he).mul
      (spin_local D ((Nat.le_add_right _ _).trans hy))).mul
        (spin_local D ((Nat.le_add_right _ _).trans hz))
  refine u.odd (by omega) hR hl (rawTriple_odd _ _ _ _ _) ?_ σ
  rw [two_mul] at hyz
  exact predict_triple_le (step_local D x ht he) (spin_center_local D y s)
    (spin_center_local D z s) (separated_of_dist D hxy) (separated_of_dist D hxz)
    (separated_of_dist D hyz) (outer_mono htU) (surface_outside D hy)
    (surface_outside D hz) (u.step ((cube_mono htU).trans hU) ht he)
    (u.center ((cube_subset hy).trans hU) hs) (u.center ((cube_subset hz).trans hU) hs)

end Transfer
end UniqueCFT.Lattice.Collision
end
