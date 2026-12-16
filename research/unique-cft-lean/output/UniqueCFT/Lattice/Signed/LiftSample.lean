module

public import UniqueCFT.Lattice.Signed.LiftTest
public import UniqueCFT.Lattice.Transfer.Cylinder
public import UniqueCFT.Analysis.Signed.Map

/-!
# Local tests coupled to their spin approximations

At each requested precision the approximation exists for all large
indices. Thus a single index may serve all four determinant entries.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Filter MeasureTheory Coupling Transfer QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U : Set (Point 2)} {F : TemperedField → ℝ}

theorem lift_field (hf : MemLp F 2 μ.toMeasure) :
    Lifted Prod.fst (law μ) μ.toMeasure (bulkMap μ (hf.toLp F)) F :=
  ⟨hf.aestronglyMeasurable, (Lp.coeFn_compMeasurePreserving (hf.toLp F) (limit_law μ)).trans
    ((limit_law μ).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)⟩

theorem Reading.approx (hf : Reading μ.toMeasure (localField U) F) (h₂ : MemLp F 2 μ.toMeasure)
    (r : Realization ν p a μ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (u : Lp ℝ 2 (law μ)) (f : SpinConfiguration → ℝ),
      PhysicalTest (a n) U f ∧ Lifted (r.spin n) (law μ) ν.val.toMeasure u f ∧
      dist u (bulkMap μ (h₂.toLp F)) ≤ ε := by
  have hm : h₂.toLp F ∈ lpMeas ℝ ℝ (localField U) 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hf.measurable.congr h₂.coeFn_toLp.symm)
  filter_upwards [r.bulk_approx hm ε hε] with n hn
  obtain ⟨T, f, u, ht, hl, he, hd⟩ := hn
  exact ⟨u, f, ⟨T, ht, hl⟩, ⟨(hl.integrable ν.val).aestronglyMeasurable, he⟩, hd⟩

end UniqueCFT.Signed

end
