module

public import UniqueCFT.Lattice.Observation.FourthPinned
public import UniqueCFT.Lattice.Contact.Definition
public import UniqueCFT.Lattice.ExternalField.Separated
import IsingI.Shell.Density
import NonGaussianQFT.Grid.Limit
import NonGaussianQFT.Fourier.Energy

/-!
Uniform fourth moments of the normalized terminal cluster mass. The
receiver set need not fill its cube. Only the terminal and the support of
the common real field must be outside a fixed enlargement of that cube.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

open IsingI BoxHit Grid UniqueCFT.Contact

variable (ν : CriticalState) {D : Finset Site} {o : Site} {r s : ℕ}

theorem grid_block_variance (hr : 0 < r) (I : Finset ↥D)
    (hI : ∀ i ∈ I, latticeRadius (i.val - o) ≤ r) :
    (∑ i ∈ I, ∑ j ∈ I, DSS.correlation (Harnack.coupling (graph D)) 0 i j) ≤
      (3 * (r : ℝ)) ^ 3 * boxSusceptibility ν (2 * r) := by
  have hc : (I.card : ℝ) ≤ (3 * (r : ℝ)) ^ 3 := by
    have h : I.card ≤ (box r).card := Finset.card_le_card_of_injOn
      (fun i : ↥D => i.val - o) (fun i hi => mem_box_iff_latticeRadius_le.mpr (hI i hi))
      (fun _ _ _ _ he => Subtype.ext (sub_left_inj.mp he))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [box_card_cast]
    have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hrow (i : ↥D) (hi : i ∈ I) :
      (∑ j ∈ I, DSS.correlation (Harnack.coupling (graph D)) 0 i j) ≤
        boxSusceptibility ν (2 * r) := by
    refine Finset.sum_le_sum_of_injOn (fun j : ↥D => j.val - i.val)
      (g := spinCorrelation ν) (t := box (2 * r))
      (fun _ _ _ _ he => Subtype.ext (sub_left_inj.mp he)) ?_ ?_
      (fun _ _ _ => ν.spinCorrelation_nonneg _)
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      apply mem_box_iff_latticeRadius_le.mpr
      rw [two_mul]
      exact (Harnack.radius_triangle j.val o i.val).trans
        (Nat.add_le_add (hI j hj) ((Harnack.radius_symm o i.val).trans_le (hI i hi)))
    · intro j _
      rw [Harnack.grid_correlation]
      exact Grid.G_le_spinCorrelation ν D _ _
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (ν.boxSusceptibility_pos _).le

/-- The block variance in the units used by the contact comparison. -/
theorem grid_block_variance_scale (L : ℕ) (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧ ∀ {D : Finset Site} {o : Site} {s : ℕ}, 0 < s →
      ∀ I : Finset ↥D, (∀ i ∈ I, latticeRadius (i.val - o) ≤ L * s) →
      (∑ i ∈ I, ∑ j ∈ I, DSS.correlation (Harnack.coupling (graph D)) 0 i j) ≤
        A * volumeScale ν s ^ 2 := by
  obtain ⟨A, hA, h⟩ := Shell.density_ratio ν
  refine ⟨(3 * (L : ℝ)) ^ 3 * (2 * (L : ℝ)) ^ 3 * A, by positivity, ?_⟩
  intro T z t ht I hI
  have hr := Nat.mul_pos hL ht
  have hR : t ≤ 2 * (L * t) :=
    (Nat.le_mul_of_pos_left _ hL).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hR' : 0 < (↑(2 * (L * t)) : ℝ) := Nat.cast_pos.mpr (ht.trans_le hR)
  have hd : density ν (2 * (L * t)) ≤ A * density ν t := by
    refine (h _ _ ht hR).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA.le
      ((div_le_one hR').mpr (Nat.cast_le.mpr hR))) (density_pos ν ht).le
  rw [density, div_le_iff₀ (by positivity)] at hd
  refine (grid_block_variance ν hr I hI).trans ?_
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  rw [volumeScale, mul_pow _ (Real.sqrt _), Real.sq_sqrt (density_pos ν ht).le]
  push_cast
  ring

/-- At every receiver scale, and uniformly in the ambient free domain,
a sufficiently wide zero-field buffer bounds the normalized fourth moment. -/
theorem exists_volume_fourth (L : ℕ) (hL : 0 < L) :
    ∃ (b : ℕ) (K : ℝ), 1 ≤ b ∧ 1 ≤ K ∧
      ∀ (D : Finset Site) (o : Site) (s : ℕ), 0 < s →
      ∀ (I : Finset ↥D) (x : ↥D) (h : ↥D → ℝ),
        (∀ i ∈ I, latticeRadius (i.val - o) ≤ L * s) →
        b * s ≤ latticeRadius (x.val - o) →
        (∀ i : ↥D, latticeRadius (i.val - o) < b * s → h i = 0) →
        opposite (Harnack.coupling (graph D)) h x
          (fun σ τ => volume (graph D) x I (volumeScale ν s) σ τ ^ 4) ≤ K := by
  obtain ⟨a, ha, hmix⟩ := Mixing.exists_exterior_two ν
  obtain ⟨A, hA, hvar⟩ := grid_block_variance_scale ν L hL
  refine ⟨a * L, max 1 (6 * A ^ 2), Nat.mul_pos (by omega) hL, le_max_left _ _, ?_⟩
  intro T z t ht I x h hI hx hh
  let U := Finset.univ.filter fun i : ↥T => a * L * t ≤ latticeRadius (i.val - z)
  have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hs (i : ↥T) (hi : i ∉ U) : h i = 0 :=
    hh i (lt_of_not_ge fun h' => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))
  have hu (i : ↥T) (hi : i ∈ U) : a * (L * t) ≤ latticeRadius (i.val - z) := by
    rw [← mul_assoc]
    exact (Finset.mem_filter.mp hi).2
  have hc := hmix T z _ (Nat.mul_pos hL ht) I U hI hu 0
  have h0 : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, DSS.correlation (Harnack.coupling (graph T)) 0 i j := by
    rw [← average_block_sq]
    exact div_nonneg (Finset.sum_nonneg fun σ _ =>
      mul_nonneg (DSS.mass_pos _ _ _).le (sq_nonneg _)) (DSS.part_pos _ _).le
  have hv : 0 < volumeScale ν t := by
    have := density_pos ν ht
    unfold volumeScale
    positivity
  refine (volume_fourth_le (graph T) h x _ hxU hs (by norm_num) hc).trans
    (le_trans ?_ (le_max_right _ _))
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h0 (hvar ht I hI) 2) (by norm_num)) (by norm_num)).trans_eq (by ring)

end UniqueCFT.Erasure
end
