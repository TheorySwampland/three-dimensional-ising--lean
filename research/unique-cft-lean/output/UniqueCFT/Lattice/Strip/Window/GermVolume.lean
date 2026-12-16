module

public import UniqueCFT.Lattice.Strip.Window.GermExhaust
public import UniqueCFT.Lattice.Strip.Window.OddsPatch
import Mathlib.Tactic.FinCases

/-! Canonical exhausting planar windows and enlargement by arbitrary
finite lower bounds. The comparison uses physical radius n, with no
condition on the growth rate of the mesh denominator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Set Filter Metric Bornology QFTModel.Ising3D Likelihood
open Narrow.Germ (planeRecord mem_planeRecord)
open QFTModel.Ising3D.QuantumFieldTheory

variable {a : ℕ → ℝ} {S V : ℕ → Finset PlaneSite}

def disks (ha : IsVanishingMesh a) (n : ℕ) :=
  regionSites ha (isBounded_closedBall (x := (0 : ℂ)) (r := (n : ℝ))) n

theorem mem_disks (ha : IsVanishingMesh a) (n : ℕ) (i : PlaneSite) :
    i ∈ disks ha n ↔ planarPoint (a n) i ∈ closedBall 0 (n : ℝ) :=
  mem_regionSites ha _ n i

theorem disks_exhaust (ha : IsVanishingMesh a) : Exhausts a (disks ha) := by
  intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  exact fun i hi => (mem_disks ha n i).mpr (closedBall_subset_closedBall (Nat.cast_le.mpr hn) hi)

theorem lifted_disks (ha : IsVanishingMesh a) (n : ℕ) :
    lifted (disks ha) n = planeRecord
      (isBounded_closedBall (x := (0 : ℂ)) (r := (n : ℝ))) (ha.1 n) := by
  ext x
  rw [lifted, Finset.mem_image, mem_planeRecord]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [lifted_planePoint]
    exact ⟨rfl, (mem_disks ha n i).mp hi⟩
  · rintro ⟨ht,hx⟩
    let i : PlaneSite := ![x 1,x 2]
    have he : planeEmbed i = x := by
      funext k
      fin_cases k
      · exact ht.symm
      · rfl
      · rfl
    rw [← he, lifted_planePoint] at hx
    exact ⟨i,(mem_disks ha n i).mpr hx,he⟩

theorem Exhausts.mono (h : Exhausts a S) (hsv : ∀ᶠ n in atTop, S n ⊆ V n) :
    Exhausts a V := by
  intro m
  filter_upwards [h m, hsv] with n hn hle
  exact fun i hi => hle (hn i hi)

theorem exists_exhaustion (ha : IsVanishingMesh a) (S : ℕ → Finset PlaneSite) :
    ∃ V : ℕ → Finset PlaneSite, (∀ n, S n ⊆ V n) ∧ Exhausts a V :=
  ⟨fun n => S n ∪ disks ha n, fun _ => Finset.subset_union_left,
    (disks_exhaust ha).mono (Eventually.of_forall fun _ => Finset.subset_union_right)⟩

theorem Exhausts.contains (h : Exhausts a V) (hs : RegularRecord a S) :
    ∀ᶠ n in atTop, S n ⊆ V n := by
  obtain ⟨U, hu, hS⟩ := hs.bounded
  obtain ⟨R, hR⟩ := hu.exists_norm_le
  filter_upwards [h ⌈R⌉₊, hS] with n hn hs'
  intro i hi
  apply hn i
  rw [mem_closedBall, dist_zero_right]
  exact (hR _ (hs' i hi)).trans (Nat.le_ceil _)

end UniqueCFT.StripWindow.Germ
end
