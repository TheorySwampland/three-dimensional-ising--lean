module

public import UniqueCFT.Conformal.Diamond.ConeDomain
public import UniqueCFT.Conformal.Diamond.FutureCore
public import UniqueCFT.Conformal.Diamond.FutureStandard

/-! The time-axis cap criterion for the actual Ising reconstruction.
Finite diamonds exhaust the future cone with their lower tip fixed.
All standardness inputs for the finite regions follow from the field
and its spacelike locality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Modular Filter
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R) {L : ℝ} (hL : 0 ≤ L)

/-- Modular spaces along the physical time axis. -/
def line : LongLine (GNS.space R) L :=
  fun T _a ha => standard (standardAt hμ hR T (hL.trans_lt ha)).1
    (standardAt hμ hR T (hL.trans_lt ha)).2

/-- The group at the limiting cone once separation has been proved. -/
def coneGroup (h' : Cyclic (Magnetic.futureAlgebra R).commutant (GNS.vacuum R)) :=
  group (standard (cyclic hR) h')

variable {D : Submodule ℂ (GNS.space R)}
    (hd : Dense (D : Set (GNS.space R))) (hc : (line hμ hR hL).Common D)
    (ha : (line hμ hR hL).Heights D)

include hd hc ha

/-- The physical future-cone action and the equal-radius interior
formula for its generator follow from the same finite-diamond readings. -/
theorem generator :
    ∃ h' : Cyclic (Magnetic.futureAlgebra R).commutant (GNS.vacuum R),
      (line hμ hR hL).InteriorGenerator (coneGroup hR h') D := by
  let r (u : ℝ) := max 1 u
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id
  have hs (u : ℝ) := standardAt hμ hR 0 (show 0 < r u from zero_lt_one.trans_le (le_max_left _ _))
  exact LongLine.future hd hc ha (cyclic hR) (fun u => (hs u).1) (fun u => (hs u).2)
    (core R hr) (Eventually.of_forall fun u => le_future R (r u)) hr (fun _ _ => rfl)

theorem dual : Cyclic (Magnetic.futureAlgebra R).commutant (GNS.vacuum R) :=
  (generator hμ hR hL hd hc ha).choose

theorem energy_eq (h' : Cyclic (Magnetic.futureAlgebra R).commutant (GNS.vacuum R))
    {a : ℝ} (ha' : L < 2*a) {x : GNS.space R} (hx : x ∈ D) :
    x ∈ (coneGroup hR h').generatorDomain ∧
      Domain.energy (coneGroup hR h') x = (line hμ hR hL).difference ha' x := by
  obtain ⟨_,he⟩ := generator hμ hR hL hd hc ha
  exact he.energy_eq ha' hx

end UniqueCFT.Diamond.Future
end
