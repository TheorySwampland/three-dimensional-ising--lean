module

public import UniqueCFT.Lattice.PlaneBlock
public import UniqueCFT.Lattice.ExternalField.Critical
import Mathlib.Tactic.Linarith

/-!
# Uniform conditional mixing in the finite plane

Pin the whole intervening plane annulus. The free-box odds estimate is
uniform in these pins and in the volume outside the annulus. Only the
radius of the inner patch is fixed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Mixing Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.BoxHit (density)

variable {ν : CriticalState} {b r R n : ℕ} {C : ℝ} {s t u : Finset PlaneSite}

private theorem rescale_odds {a b c d : ℝ} (h : a * b ≤ C * (c * d)) (q : ℝ) :
    a / q * (b / q) ≤ C * (c / q * (d / q)) := by
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (mul_self_nonneg _)

theorem planeBoxLaw_crossRatio (h : ExteriorCrossRatio ν b C) (hr : 0 < r)
    (hR : b * r ≤ R) (hs : s ⊆ planeBox n) (ht : t ⊆ planeBox n) (hu : u ⊆ planeBox n)
    (hin : s ⊆ planeBox r) (hout : Disjoint t (planeBox R)) (z : Pattern u) :
    CrossRatioBound (pinnedTable (planeBoxLaw n) s t z)
      (1 + C * Real.sqrt (density ν R / density ν r)) := by
  have hi : ∀ i ∈ planeBlock hs, latticeRadius (i.val - 0) ≤ r := by
    intro i hi
    obtain ⟨j, he⟩ := (mem_planeBlock_iff hs i).mp hi
    rw [sub_zero, ← he]
    exact mem_box_iff_latticeRadius_le.mp (mem_planeBox.mp (hin j.prop))
  have ho : ∀ i ∈ planeBlock ht, R ≤ latticeRadius (i.val - 0) := by
    intro i hi
    obtain ⟨j, he⟩ := (mem_planeBlock_iff ht i).mp hi
    rw [sub_zero, ← he]
    exact le_of_not_ge fun hle => Finset.disjoint_left.mp hout j.prop
      (mem_planeBox.mpr (mem_box_iff_latticeRadius_le.mpr hle))
  have hp := h.pinned (box n) 0 r R hr hR _ _ hi ho 0 (planeBlock hu) (planeBlockPattern hu z)
  intro x y w v
  simp only [planeBoxLaw_pinnedTable hs ht hu]
  exact rescale_odds
    (hp (planeBlockPattern hs x) (planeBlockPattern hs y)
      (planeBlockPattern ht w) (planeBlockPattern ht v)) _

private theorem planeBox_mono : Monotone planeBox := by
  intro i j hij x hx
  exact mem_planeBox.mpr (mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp (mem_planeBox.mp hx)).trans hij))

private theorem exists_plane_cost_le (ν : CriticalState) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ r R : ℕ, 0 < r → a * r ≤ R →
      C * Real.sqrt (density ν R / density ν r) ≤ ε := by
  obtain ⟨a, ha, h⟩ := exists_density_cost_le_half ν (C / ε)
  refine ⟨a, ha, fun r R hr hR => ?_⟩
  have hh := h r R hr hR
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hh
  linarith

/-- For any fixed patch and any prescribed accuracy, it suffices to
observe one finite buffer, uniformly over all sufficiently large boxes. -/
theorem planeBoxLaw_exteriorMixing (ν : CriticalState) :
    ExteriorMixing planeBoxLaw planeBox atTop := by
  obtain ⟨b, C, _, _, hc⟩ := exists_exterior_crossRatio ν
  intro s D hD
  have hε : 0 < D ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hD (by decide))
  obtain ⟨a, ha, hcost⟩ := exists_plane_cost_le ν C hε
  obtain ⟨r, hr, hs⟩ := ((eventually_gt_atTop 0).and
    (tendsto_planeBox.eventually (eventually_ge_atTop s))).exists
  let R := max a b * r
  have haR : a * r ≤ R := Nat.mul_le_mul_right r (le_max_left _ _)
  have hbR : b * r ≤ R := Nat.mul_le_mul_right r (le_max_right _ _)
  have hrR : r ≤ R := (Nat.le_mul_of_pos_left r (show 0 < a by omega)).trans haR
  have hsR : s ⊆ planeBox R := hs.trans (planeBox_mono hrR)
  refine ⟨planeBox R, hsR, ?_⟩
  filter_upwards [eventually_ge_atTop R] with n hn
  intro z
  have hRn : planeBox R ⊆ planeBox n := planeBox_mono hn
  refine (planeBoxLaw_crossRatio hc hr hbR (hsR.trans hRn) Finset.sdiff_subset
    (Finset.sdiff_subset.trans hRn) hs disjoint_sdiff_self_left z).mono
    (fun _ _ => measureReal_nonneg) ?_
  linarith only [hcost r R hr haR]

end UniqueCFT
end
