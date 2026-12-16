module

public import UniqueCFT.Lattice.Narrow.GermSites
public import UniqueCFT.Lattice.Transfer.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A cube for each local report on every sufficiently fine mesh.
Each cube separates one retained record from the entire collection of
other reports, other retained records, and the exterior bulk test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open Filter Set Metric Bornology QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {a : ℕ → ℝ} {l η δ : ℝ} {U : Set ℂ} {i : PlaneSite}
    {S T : ℕ → Finset Site} {H : ℕ → PlaneSite → Finset Site}

theorem gap_diverges (ha : IsVanishingMesh a) (hη : 0 < η) :
    Tendsto (fun n => gap (a n) η) atTop atTop := by
  have h : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  have ht := (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop
    (show 0 < η / 16 by positivity)
  simp only [Function.comp_def, ← div_eq_mul_inv] at ht
  exact tendsto_nat_floor_atTop.comp ht

/-- All shells whose radii differ from the selected radius by at most
the lattice gap are supported in the fixed physical annulus. -/
theorem eventual_shells (ha : IsVanishingMesh a) (hη : 0 < η) (hs : η < l / 10) :
    ∀ᶠ n in atTop, ∀ (j : PlaneSite) (t : ℕ),
      radius (a n) l η ≤ t + gap (a n) η → t ≤ radius (a n) l η + gap (a n) η →
      ∀ z ∈ Transfer.shell (origin (a n) l j) t, latticePoint (a n) z ∈ shell l η j := by
  filter_upwards [ha.2.eventually_le_const (show 0 < η / 64 by positivity)] with n hn
  exact fun _ _ hl hu _ hz => shell_sites (ha.1 n) hη hs hn hl hu hz

/-- Actual integer cubic separation for one component of the finite cover. -/
def separation (ha : IsVanishingMesh a) (hU : IsBounded U)
    (hl : 0 < l) (hη : 0 < η) (hs : η < l / 10) (hδ : l ≤ δ)
    (hi : i ∈ cells hU hl)
    (hS : ∀ᶠ n in atTop, ∀ x ∈ S n, x 0 = 0)
    (hT : ∀ᶠ n in atTop, ∀ y ∈ T n, ∀ z ∈ U, δ ≤ dist (latticePoint (a n) y) (lift z))
    (hH : ∀ᶠ n in atTop, ∀ j ∈ cells hU hl, ∀ y ∈ H n j,
      latticePoint (a n) y ∈ shell l η j) :
    Transfer.CubicSeparation
      (fun n => piece U l η (a n) i (S n))
      (fun n => exterior hU hl η (a n) i (S n) (T n) (H n)) where
  center n := origin (a n) l i
  radius n := radius (a n) l η
  gap n := gap (a n) η
  ratio := ratio l η
  ratio_pos := Nat.ceil_pos.mpr (by positivity)
  diverges := gap_diverges ha hη
  geometry := by
    filter_upwards [ha.2.eventually_le_const (show 0 < η / 64 by positivity), hS, hT, hH]
      with n hn hs' ht hh
    exact ⟨radius_ratio (ha.1 n) hη hs hn,
      fun _ hx => inner_sites (ha.1 n) hη hs hn (piece_inner hs' hx),
      fun _ hx => outer_sites (ha.1 n) hη hs hn
        (exterior_outer hU hl hη hi hδ hs' ht hh hx)⟩

end UniqueCFT.Narrow.Germ
end
