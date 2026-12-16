module

public import UniqueCFT.Lattice.GermJoin.Generation
public import UniqueCFT.Lattice.GermJoin.Window
public import UniqueCFT.Lattice.Reserve.Neighborhood
public import UniqueCFT.Entropy.Kosaki.GermUnion

/-! Generation and splitting of the actual planar records of every
variance-normalized lattice limit. The separation is used only for
individual finite collections of tiles before the gap tends to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Set Metric Coupling
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

namespace Coupling

theorem separated_join (hμ : IsSubsequentialScalingLimit ν p a μ) : SeparatedJoin μ := by
  intro U V hU hV d hd hsep
  exact (lpMeas_localGerm_union hU hV
    (exists_separated_neighborhoods (ν := ν) hμ hU ⟨d, hd, hsep⟩)).le

theorem locallyGenerated (hμ : IsSubsequentialScalingLimit ν p a μ) : LocallyGenerated μ :=
  locallyGenerated_of_separated (ν := ν) hμ (separated_join (ν := ν) hμ)

theorem germ_union_curve_le {K Γ : Set ℂ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : CurveCover (frontier K)) (hc : IsClosed Γ) (hΓ : CurveCover Γ) :
    lpMeas ℝ ℝ (localGerm (K ∪ Γ)) 2 μ.toMeasure ≤ lpMeas ℝ ℝ (localGerm K) 2 μ.toMeasure :=
  (locallyGenerated (ν := ν) hμ).union_curve_le hK hc hΓ

end Coupling

namespace Entropy.Planar.Records

variable (D : Records μ)

/-- The whole plane splits at every core and so does the exterior of
a smaller core. Both assertions hold modulo null events. -/
theorem split (hμ : IsSubsequentialScalingLimit ν p a μ) : D.system.Split :=
  D.split_of_generation (locallyGenerated (ν := ν) hμ)

theorem seam_generate (hμ : IsSubsequentialScalingLimit ν p a μ) {r : ℝ}
    (i : Patch) (c : ℂ) (S : Set Patch) (hf : D.system.Fine (i.window \ sphere c r) S)
    (s : Set TemperedField) (hs : MeasurableSet[localGerm i.window] s) :
    ∃ t, MeasurableSet[⨆ j : ↥S, localGerm j.val.window] t ∧ s =ᵐ[μ.toMeasure] t :=
  D.generate_of_fine (locallyGenerated (ν := ν) hμ) (CurveCover.sphere c r) i S hf s hs

end Entropy.Planar.Records
end UniqueCFT
end
