module

public import UniqueCFT.Lattice.Transfer.Family
public import UniqueCFT.Lattice.Narrow.GermPrediction
public import UniqueCFT.Lattice.Narrow.GermSeparation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Simultaneous separation of the retained blocks of a planar record

The exact Gibbs separator lies outside all the sites used by its own
report. The exterior comparison includes every other retained piece,
every other report, and the entire distant bulk test.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Bornology Entropy Entropy.Transfer Mixing Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ν : CriticalState} {l η D : ℝ} {U : Set ℂ} {a : ℕ → ℝ}
    {S T : ℕ → Finset Site} {H : ℕ → PlaneSite → Finset Site}

/-- The cost of using a remote label after the exact shell cut.
It is fixed before choosing the precision of the report. -/
structure GridCost (ν : CriticalState) (l η : ℝ) where
  d : ℕ
  C : ℝ
  hd : 1 ≤ d
  hC : 1 ≤ C
  bound : ∀ (o : Site) (s R : ℕ), d ≤ R → s ≤ ratio l η * R → ∀ A B : Finset Site,
    (∀ i ∈ A, latticeRadius (i - o) < s) →
    (∀ j ∈ B, s + R ≤ latticeRadius (j - o)) →
    Separates ν.val A (Transfer.shell o s) B ∧
      CrossRatioBound (pair ν.val (Transfer.shell o s) B) C

theorem grid_cost (ν : CriticalState) (hl : 0 < l) (hη : 0 < η) :
    Nonempty (GridCost ν l η) := by
  obtain ⟨d, C, hd, hC, hb⟩ := exists_screen_constant ν (ratio l η)
    (Nat.ceil_pos.mpr (by positivity))
  exact ⟨d, C, hd, hC, hb⟩

def wall (a l η : ℝ) (i : PlaneSite) := Transfer.shell (origin a l i) (radius a l η)

/-- A geometric condition on the sites used by the noisy observation. -/
def Inside (a l η : ℝ) (i : PlaneSite) (J : Finset Site) : Prop :=
  ∀ x ∈ J, latticePoint a x ∈ shell l η i ∧ latticeRadius (x - origin a l i) < radius a l η

theorem GridCost.cut (c : GridCost ν l η) (ha : IsVanishingMesh a)
    (hU : IsBounded U) (hl : 0 < l) (hη : 0 < η) (hs : η < l / 10) (hlD : l ≤ D)
    (hS : ∀ᶠ n in atTop, ∀ x ∈ S n, x 0 = 0)
    (hT : ∀ᶠ n in atTop, ∀ y ∈ T n, ∀ z ∈ U, D ≤ dist (latticePoint (a n) y) (lift z))
    (hH : ∀ᶠ n in atTop, ∀ j ∈ cells hU hl, Inside (a n) l η j (H n j)) :
    ∀ᶠ n in atTop, ∀ i ∈ cells hU hl,
      let A := piece U l η (a n) i (S n) ∪ H n i
      let B := exterior hU hl η (a n) i (S n) (T n) (H n)
      Separates ν.val A (wall (a n) l η i) B ∧
        CrossRatioBound (pair ν.val (wall (a n) l η i) B) c.C := by
  filter_upwards [ha.2.eventually_le_const (show 0 < η / 64 by positivity), hS, hT, hH,
    (gap_diverges ha hη).eventually (eventually_ge_atTop c.d)] with n hm hp ht hh hg
  intro i hi
  apply c.bound _ _ _ hg (radius_ratio (ha.1 n) hη hs hm)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have he := inner_sites (ha.1 n) hη hs hm (piece_inner hp hx)
      have hd := c.hd
      omega
    exact (hh _ hi x hx).2
  intro y hy
  exact outer_sites (ha.1 n) hη hs hm
    (exterior_outer hU hl hη hi hlD hp ht (fun j hj z hz => (hh j hj z hz).1) hy)

theorem exterior_contains (hU : IsBounded U) (hl : 0 < l) (η a : ℝ)
    (S T : Finset Site) (H : PlaneSite → Finset Site)
    (i j : ↥(cells hU hl)) (hne : j ≠ i) :
    piece U l η a j.val S ∪ H j.val ⊆ exterior hU hl η a i.val S T H := by
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨j.val, Finset.mem_erase.mpr ⟨fun he => hne (Subtype.ext he), j.property⟩, hx⟩)

end UniqueCFT.Narrow.Germ
end
