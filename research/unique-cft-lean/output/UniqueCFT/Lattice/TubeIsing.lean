module

public import UniqueCFT.Entropy.TubeContact
public import UniqueCFT.Lattice.PlaneEntropy

/-! Straight-arm identities for the zero-time quantum entropy of the
critical lattice state, with no extra hypotheses on that state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy.Sweep QFTModel.Ising3D MeasureTheory Filter Set
open scoped Topology
variable (ν : CriticalState)

theorem planeEntropy_cost_concave (r : ℝ) :
    ConcaveOn ℝ (Ici 0) (cost (planeEntropy ν) r) :=
  cost_concave (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_nonneg ν) r

theorem planeEntropy_tendsto_stripRate {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun l => stripCost (planeEntropy ν) w l / l) atTop
      (𝓝 (stripRate (planeEntropy ν) w)) :=
  tendsto_stripRate (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_nonneg ν) (planeEntropy_siteBound ν) hw

theorem planeEntropy_countable_not_straightSweep :
    {r | 0 < r ∧ ¬StraightSweep (planeEntropy ν) r}.Countable :=
  countable_not_straightSweep (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_nonneg ν) (planeEntropy_siteBound ν)

theorem planeEntropy_ae_straightSweep :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), StraightSweep (planeEntropy ν) r :=
  ae_straightSweep (planeEntropy_submodular ν) (planeEntropy_translation ν)
    (planeEntropy_nonneg ν) (planeEntropy_siteBound ν)

/-- The first derivative of the disk entropy divided by π, after deducting
the full strip rate, equals the iterated contact limit. It controls every
finite pair of arms, including pairs with very different lengths. -/
theorem planeEntropy_contact_limit :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      let S := planeEntropy ν
      let L := deriv (diskCost S) r / Real.pi - stripRate S (2 * r)
      0 ≤ L ∧
      Tendsto (fun u => limUnder atTop (fun v => contact S r u v / u)) (𝓝[>] 0) (𝓝 L) ∧
      ∀ u v, 0 ≤ u → 0 ≤ v → 0 ≤ contact S r u v ∧ contact S r u v ≤ min u v * L := by
  filter_upwards [planeEntropy_ae_straightSweep ν] with r h
  dsimp only
  rw [← h.contactRate_eq]
  exact ⟨h.nonneg,h.iterated_rate,h.contact_bounds⟩

end UniqueCFT
end
