module

public import UniqueCFT.Entropy.SweepSample
import Mathlib.MeasureTheory.Group.Integral

/-! Euclidean invariance of the sample mean. Integer stationarity of the
underlying observable suffices for arbitrary real translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set
variable {S : Finset Site → ℝ} {A B : Set ℂ}

/-- Relabeling a lattice translate back into the initial sample. -/
theorem sites_add (ha : Window A) (a : Circle) (z : ℂ) (i : Site) :
    (sites (a,embed i + z) A).image (fun j => j + i) = sites (a,z) A := by
  have h (j : Site) : j ∈ sites (a, embed i + z) A ↔ j + i ∈ sites (a,z) A := by
    rw [mem_sites ha.bounded, mem_sites ha.bounded]
    simp only [position, map_add, add_assoc]
  ext j
  simp only [Finset.mem_image, h]
  exact ⟨fun ⟨k,hk,he⟩ => he ▸ hk,
    fun hj => ⟨j - i, by simpa, sub_add_cancel _ _⟩⟩

theorem integral_displacement_add (hs : TranslationInvariant S) (ha : Window A)
    (a : Circle) (v : ℂ) :
    (∫ z in cell, S (sites (a,v + z) A)) = ∫ z in cell, S (sites (a,z) A) :=
  integral_cell_add (fun z => S (sites (a,z) A)) v (fun i z => by
    rw [← hs i (sites (a, embed i + z) A), sites_add ha])

/-- Translating an entire window in the Euclidean plane preserves its mean. -/
theorem average_translate (hs : TranslationInvariant S) (ha : Window A) (hb : Window B)
    (v : ℂ) (h : ∀ z, z ∈ B ↔ v + z ∈ A) : average S B = average S A := by
  rw [average_eq_iterated S hb, average_eq_iterated S ha]
  apply integral_congr_ae
  filter_upwards with a
  rw [← integral_displacement_add hs ha a ((rotation a).symm v)]
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg S
  ext i
  rw [mem_sites hb.bounded, mem_sites ha.bounded, h]
  simp only [position, map_add, LinearIsometryEquiv.apply_symm_apply, add_left_comm]

/-- Rotating the window corresponds to left multiplication of the random
orientation. No rotational symmetry of the lattice observable is used. -/
theorem average_rotate (S : Finset Site → ℝ) (ha : Window A) (hb : Window B)
    (b : Circle) (h : ∀ z, z ∈ B ↔ rotation b z ∈ A) : average S B = average S A := by
  rw [average_eq_iterated S hb, average_eq_iterated S ha,
    ← integral_mul_left_eq_self (fun a => ∫ z in cell, S (sites (a,z) A)) b]
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg S
  ext i
  rw [mem_sites hb.bounded, mem_sites ha.bounded, h]
  simp only [position, rotation_apply, Circle.coe_mul, mul_assoc]

/-- A rigid motion preserves the mean for a stationary lattice observable. -/
theorem average_rigid (hs : TranslationInvariant S) (ha : Window A) (hb : Window B)
    (v : ℂ) (b : Circle) (h : ∀ z, z ∈ B ↔ v + rotation b z ∈ A) :
    average S B = average S A := by
  let U := (fun z => v + z) ⁻¹' A
  have hU : Window U := by
    refine ⟨ha.measurable.preimage (measurable_const.add measurable_id), ?_⟩
    obtain ⟨R,hR⟩ := ha.bounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖v‖, ?_⟩
    intro z hz
    have ht := norm_sub_le (v + z) v
    rw [add_sub_cancel_left] at ht
    exact ht.trans (add_le_add_left (hR (v + z) hz) _)
  exact (average_rotate S hU hb b h).trans (average_translate hs ha hU v (fun _ => Iff.rfl))

end UniqueCFT.Entropy.Sweep
end
