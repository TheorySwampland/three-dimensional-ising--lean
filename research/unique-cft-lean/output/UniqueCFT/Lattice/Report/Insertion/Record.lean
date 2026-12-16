module

public import UniqueCFT.Lattice.Report.Insertion.Factor
public import UniqueCFT.Lattice.Report.Lift.FineShift
public import UniqueCFT.Lattice.Report.Lift.Interior
public import UniqueCFT.Lattice.Report.Null.Field

/-! The finite coarse record obtained from the true sensor gain.
All words, including words whose support misses the origin, are
identified on one full-measure set of magnetic fields. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {μ : FieldLaw} {mesh : ℕ → ℝ}
    {K : Kernel P.menu.A} {Δ : ℝ}

theorem blockMass_after (K : Kernel P.menu.A) (D : Radial.Step P n w a)
    (u : Radial.Space P.menu.A) (Δ : ℝ) (x : Site → P.menu.A) (X : TemperedField) (j : Site) :
    (∑ t, blockMass K D u x (fine n D.positive Δ X) j t) =
      (after P D.slot K n D.positive Δ (D.gain u)
        (Coupling.shift (latticePoint 1 j) X)).mass (x j) := by
  rw [after,Law.bind_mass,Law.mean]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [blockMass]
  apply congrArg (· * _)
  unfold product Law.array
  dsimp only
  exact Finset.prod_congr rfl fun k _ => by rw [fine_offset]; rfl

theorem reading_after (K : Kernel P.menu.A) (D : Radial.Step P n w a)
    (u : Radial.Space P.menu.A) (Δ : ℝ) (X : TemperedField)
    (O : Finset Site) (x : Site → P.menu.A) :
    Null.reading K a (cells n O) (factor D u O x) (fine n D.positive Δ X) =
      record (after P D.slot K n D.positive Δ (D.gain u)) O x X := by
  refine Eq.trans ?_ ((table_unit K D u O x (fine n D.positive Δ X)).trans ?_)
  · simp only [Null.reading,tableWeight,mul_one]
  exact Finset.prod_congr rfl fun j _ => blockMass_after K D u Δ x X j

theorem blockMass_ae (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (D : Radial.Step P n w a) (u : Radial.Space P.menu.A)
    (hK : ∀ᵐ X ∂μ.toMeasure, after P D.slot K n D.positive Δ (D.gain u) X = K X) :
    ∀ᵐ X ∂μ.toMeasure, ∀ (j : Site) (x : Site → P.menu.A),
      (∑ t, blockMass K D u x (fine n D.positive Δ X) j t) =
        (K (Coupling.shift (latticePoint 1 j) X)).mass (x j) := by
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [(Coupling.shift_preserving hμ (latticePoint 1 j)).quasiMeasurePreserving.ae hK]
    with X hX
  intro x
  rw [blockMass_after,hX]

theorem reading_factor (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (D : Radial.Step P n w a) (u : Radial.Space P.menu.A)
    (hK : ∀ᵐ X ∂μ.toMeasure, after P D.slot K n D.positive Δ (D.gain u) X = K X) :
    ∀ᵐ X ∂μ.toMeasure, ∀ (O : Finset Site) (x : Site → P.menu.A),
      Null.reading K a (cells n O) (factor D u O x) (fine n D.positive Δ X) =
        record K O x X := by
  filter_upwards [blockMass_ae hμ D u hK] with X hX
  intro O x
  refine Eq.trans ?_ ((table_unit K D u O x (fine n D.positive Δ X)).trans ?_)
  · simp only [Null.reading,tableWeight,mul_one]
  exact Finset.prod_congr rfl fun j _ => hX j x

end UniqueCFT.Report.Lift
end
