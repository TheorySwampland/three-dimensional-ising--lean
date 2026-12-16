module

public import UniqueCFT.Lattice.Fusion.Leg.Reverse
public import IsingI.BoxHit.Definition
import IsingI.Interior
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison of the two possible normalizations for a leg: the mean
correlation on a cube, and the correlation at a fixed site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density density_pos)

theorem spin_swap (ν : CriticalState) (x y : Site) :
    spinCorrelation ν (y-x) = spinCorrelation ν (x-y) := by
  rw [← ν.correlate,← ν.correlate]
  simp_rw [mul_comm (spinValue _ x)]

theorem half_density (ν : CriticalState) {s : ℕ} (hs : 0 < s)
    {v : Site} (hv : s ≤ 2 * latticeRadius v) :
    spinCorrelation ν v ≤ 216 * density ν s := by
  let t := (s + 1) / 2
  have ht : 0 < t := by unfold t; omega
  have hts : t ≤ s := by unfold t; omega
  have htv : t ≤ latticeRadius v := by unfold t; omega
  have hsub : box t ⊆ box s := fun _ hy =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hy).trans hts)
  have hχ : boxSusceptibility ν t ≤ boxSusceptibility ν s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y
  have hst : (s : ℝ) ≤ 2 * (t : ℝ) := by
    exact_mod_cast (show s ≤ 2 * t by unfold t; omega)
  refine (ν.selectionMMS.upper v).trans ((ν.selectionMMS.antitone htv).trans ?_)
  rw [density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (2 * (t : ℝ))^3 * axialCorrelation ν t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hst _)
        (ν.spinCorrelation_nonneg _)
    _ = 8 * ((t : ℝ)^3 * axialCorrelation ν t) := by ring
    _ ≤ 8 * (27 * boxSusceptibility ν t) :=
      mul_le_mul_of_nonneg_left (ν.selectionMMS.axial_cube_le t ht) (by norm_num)
    _ ≤ _ := by linarith only [hχ]

private def corner (n : ℕ) : Site := fun _ => n

private theorem corner_radius (n : ℕ) : latticeRadius (corner n) = n := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · change (n : ℤ).natAbs ≤ n
    simp
  · have h := Finset.le_sup (f := fun j => (corner n j).natAbs)
      (Finset.mem_univ (0 : Fin 3))
    simpa only [corner,Int.natAbs_natCast] using! h

/-- The ratio is small in either order if the denominator is read on
the smaller length scale. -/
structure DensityGap (ν : CriticalState) (L : ℕ) (ε : ℝ) : Prop where
  pos : 1 ≤ L
  fromCube {n : ℕ} {z : Site} : 0 < n → L * n ≤ latticeRadius z →
    spinCorrelation ν z / density ν n ≤ ε
  toCube {m : ℕ} {z : Site} : 0 < m → 0 < latticeRadius z → L * latticeRadius z ≤ m →
    density ν m / spinCorrelation ν z ≤ ε

theorem density_gap (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, DensityGap ν L ε := by
  obtain ⟨C,hC,h⟩ := IsingI.Interior.density_le_correlation ν
  obtain ⟨A,ha,ha'⟩ := reverse_leg ν (show 0 < ε / 216 by positivity)
  obtain ⟨B,hb,hb'⟩ := reverse_leg ν (show 0 < ε / C by positivity)
  refine ⟨max A B,ha.trans (le_max_left ..),?_,?_⟩
  · intro n z hn hz
    have hg := ha' (corner n) z (by rwa [corner_radius]) (by
      rw [corner_radius]
      exact (Nat.mul_le_mul_right _ (le_max_left ..)).trans hz)
    apply (div_le_iff₀ (density_pos ν hn)).mpr
    have ht := half_density ν hn (v := corner n) (by rw [corner_radius]; omega)
    exact (hg.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq (by ring)
  · intro m z hm hz hzm
    have hg := hb' z (corner m) hz (by
      rw [corner_radius]
      exact (Nat.mul_le_mul_right _ (le_max_right ..)).trans hzm)
    apply (div_le_iff₀ (spin_pos ν z)).mpr
    have ht := h m hm (corner m) (by rw [corner_radius]; omega)
    exact (ht.trans (mul_le_mul_of_nonneg_left hg hC.le)).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ hC.ne'])

theorem DensityGap.shrink {ν : CriticalState} {L m n : ℕ} {ε : ℝ}
    (h : DensityGap ν L ε) (hn : 0 < n) (hm : 0 < m) (hsep : L*(L*n) ≤ m) :
    density ν m / density ν n ≤ ε^2 := by
  let z := corner (L * n)
  have he : latticeRadius z = L * n := corner_radius _
  have hz : 0 < latticeRadius z := by rw [he]; exact Nat.mul_pos h.pos hn
  have h₁ := h.fromCube hn he.ge
  have h₂ := h.toCube hm hz (by rwa [he])
  rw [sq]
  exact (div_mul_div_cancel₀ (spin_pos ν z).ne').symm.trans_le
    (mul_le_mul h₂ h₁ (div_nonneg (spin_pos ν z).le (density_pos ν hn).le)
      ((div_nonneg (density_pos ν hm).le (spin_pos ν z).le).trans h₂))

end UniqueCFT.Fusion
end
