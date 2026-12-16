module

public import UniqueCFT.Entropy.SweepResult
public import UniqueCFT.Lattice.Pinned.Disk
public import UniqueCFT.Lattice.Strip.Entropy
public import UniqueCFT.Lattice.TubeIsing
import Mathlib.Tactic.Linarith

/-! The original lattice disk and strip estimates, evaluated in the
critical free state. The only parameter is the critical state itself.
The entropy observable always uses one common rotated and translated
integer lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep QFTModel.Ising3D MeasureTheory Filter Set
open scoped Topology Real
variable (ν : CriticalState)

theorem planeEntropy_exteriorMonotone : ExteriorMonotone (planeEntropy ν) :=
  regionEntropy_exteriorMonotone (planeLaw ν)

theorem planeEntropy_straightSweep {r : ℝ} (hr : 0 < r) :
    StraightSweep (planeEntropy ν) r :=
  (planeStripEntropy ν).straightSweep hr

theorem planeEntropy_disk_integral {r : ℝ} (hr : 0 ≤ r) :
    diskCost (planeEntropy ν) r =
      ∫ t in (0 : ℝ)..r, 2 * π * t * rootMean (planeEntropy ν) t :=
  diskCost_integral (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_siteBound ν) (planeEntropy_empty ν) hr

/-- The iterated contact limit is valid at every positive radius, including
radii chosen along a sequence of scales. -/
theorem planeEntropy_contact_limit_at {r : ℝ} (hr : 0 < r) :
    let S := planeEntropy ν
    let L := deriv (diskCost S) r / π - stripRate S (2*r)
    0 ≤ L ∧
    Tendsto (fun u => limUnder atTop (fun v => contact S r u v / u)) (𝓝[>] 0) (𝓝 L) ∧
    ∀ u v, 0 ≤ u → 0 ≤ v → 0 ≤ contact S r u v ∧ contact S r u v ≤ min u v * L := by
  have h := planeEntropy_straightSweep ν hr
  dsimp only
  rw [← h.contactRate_eq]
  exact ⟨h.nonneg,h.iterated_rate,h.contact_bounds⟩

theorem planeEntropy_diskSlope_eq :
    diskSlope (planeEntropy ν) = π * stripCeiling (planeEntropy ν) := by
  obtain ⟨_,_,_,_,hd⟩ := planeDiskExterior ν
  exact hd.diskSlope_eq (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_empty ν) (planeEntropy_nonneg ν) (planeEntropy_siteBound ν)
    (planeEntropy_exteriorMonotone ν)

theorem planeEntropy_tendsto_disk :
    Tendsto (fun r => diskCost (planeEntropy ν) r / r) atTop
      (𝓝 (π * stripCeiling (planeEntropy ν))) := by
  obtain ⟨_,_,_,_,hd⟩ := planeDiskExterior ν
  exact hd.tendsto_disk_perimeter (planeStripEntropy ν) (planeEntropy_exteriorMonotone ν)

/-- A single correction controls all large radii, including the derivative
at the starting point. -/
theorem planeEntropy_disk_monotone :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧
      MonotoneOn (fun r => (diskCost (planeEntropy ν) r - K) / r) (Ici R) ∧
      ∀ r, R ≤ r →
        diskRemainder (planeEntropy ν) r ≤ K ∧
        -K ≤ r * deriv (diskCost (planeEntropy ν)) r - diskCost (planeEntropy ν) r := by
  obtain ⟨C,d,hC,_,hd⟩ := planeDiskExterior ν
  have he := planeEntropy_exteriorMonotone ν
  refine ⟨141*C/4,max 1 (4*d),by linarith,zero_lt_one.trans_le (le_max_left _ _),
    hd.ratio_monotone (planeEntropy_submodular ν) (planeEntropy_translation ν)
      (planeEntropy_siteBound ν) he (planeEntropy_empty ν) (planeEntropy_nonneg ν),?_⟩
  intro r hr
  exact ⟨hd.diskRemainder_le (planeStripEntropy ν) he hr,
    by simpa only [neg_div,neg_mul] using hd.disk_derivative_lower (planeStripEntropy ν) he hr⟩

/-- The accumulated contact cost has a logarithmic upper bound from any
sufficiently large initial radius. The same constants give the lower
bound for the disk remainder. -/
theorem planeEntropy_integral_contact :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ x y, R ≤ x → x ≤ y →
      π * (∫ r in x..y, contactRate (planeEntropy ν) r) ≤
        141*C/4 - diskRemainder (planeEntropy ν) x + C/2 * Real.log (y/x) ∧
      diskRemainder (planeEntropy ν) x - C/2 * Real.log (y/x) ≤ diskRemainder (planeEntropy ν) y := by
  obtain ⟨C,d,hC,_,hd⟩ := planeDiskExterior ν
  exact ⟨C,max 1 (4*d),hC,zero_lt_one.trans_le (le_max_left _ _),fun _ _ hx hxy =>
    hd.integral_contact_le (planeStripEntropy ν) (planeEntropy_exteriorMonotone ν) hx hxy⟩

end UniqueCFT
end
