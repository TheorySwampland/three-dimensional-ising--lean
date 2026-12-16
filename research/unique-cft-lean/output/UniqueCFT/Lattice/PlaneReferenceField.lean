module

public import UniqueCFT.Lattice.PlaneReference
public import UniqueCFT.Lattice.Strip.Window.FieldRatio
public import UniqueCFT.Lattice.Strip.Window.KernelGerm
public import UniqueCFT.Lattice.Strip.Window.GermRecovery
public import UniqueCFT.Lattice.Strip.Window.GermRecord

/-! Physical realization of the conditional density identity on the
magnetic field. An observation on the plane and the corresponding
finite restriction of the three-dimensional field differ only by
relabeling the sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Kosaki Planar Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling UniqueCFT.Transfer

variable {ν : CriticalState} {norm : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {r : UniqueCFT.Transfer.Realization ν norm a μ}
    {S E F : ℕ → Finset PlaneSite} {V O R : Set ℂ}

private theorem spin_recovery
    (h : GermRecovery (bulkMap μ) (germSpace μ V)
      (fun n => UniqueCFT.Transfer.spinSpace (r.measure n) (lifted S n))) :
    GermRecovery (bulkMap μ) (germSpace μ V) (planeSpinSpace r.measure S) := by
  apply h.enlarge
  exact Eventually.of_forall fun n => (Germ.spinSpace_eq r.measure S n).le

/-- The reciprocal likelihood gives the prescribed conditional law
simultaneously for all bounded tests on the reference window. -/
theorem FieldRatio.reference
    (q : FieldRatio (planeLaw ν) (law μ) globalGerm Prod.fst (sample r) S E F)
    (hro : R ⊆ O) (hd : ∀ n, Disjoint (S n) (E n ∪ F n))
    (hV : GermRecovery (bulkMap μ) (germSpace μ V)
      (fun n => UniqueCFT.Transfer.spinSpace (r.measure n) (lifted (fun j => S j ∪ E j) n)))
    (hO : GermRecovery (bulkMap μ) (germSpace μ O)
      (fun n => UniqueCFT.Transfer.spinSpace (r.measure n) (lifted (fun j => E j ∪ F j) n)))
    (hR : GermLimit (bulkMap μ) (germSpace μ R)
      (fun n => UniqueCFT.Transfer.spinSpace (r.measure n) (lifted E n))) :
    Reference μ.toMeasure (localGerm V) (localGerm O) (localGerm R)
      (fun z => (q.value z)⁻¹) := by
  let : Fact (localGerm R ≤ (inferInstance : MeasurableSpace TemperedField)) :=
    ⟨localGerm_le R⟩
  have hk : AEStronglyMeasurable q.value μ.toMeasure :=
    (q.measurable.mono (localGerm_le Set.univ) le_rfl).aestronglyMeasurable
  have hr : GermLimit (bulkMap μ) (germSpace μ R) (planeSpinSpace r.measure E) :=
    Germ.Limit.of_spin (hσ := r.measure) (hX := limit_law μ) (U := E) hR
  exact (reference_of_ratio (limit_law μ) r.measure (localGerm_le V) (localGerm_le O)
    (localGerm_mono hro) hd (spin_recovery hV) (spin_recovery hO) hr
    (zero_lt_one.trans_le q.one)
    (q.bound.mono fun n hn ω => hn (E n) (sample r n ω)) hk q.tendsto).1

end UniqueCFT.StripWindow.Likelihood
end
