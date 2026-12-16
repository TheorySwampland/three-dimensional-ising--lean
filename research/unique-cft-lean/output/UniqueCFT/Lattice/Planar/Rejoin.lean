module

public import UniqueCFT.Lattice.Planar.Annular
public import UniqueCFT.Lattice.Planar.LocalSplit

/-! The physical type I inclusion and the thickened duality theorem
supply both parts of the annular estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    {N : Net H} {S : Geometry.Wedge.System H} {b L : ℝ}

include hμ

theorem annularSplit : TypeI.AnnularSplit D.net :=
  D.annular_of_split (ν := ν) hμ (D.localSplit (ν := ν) hμ)

theorem annular_plane
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = represent e (D.net (ball z r))) :
    TypeI.AnnularSplit (planeNet N) :=
  D.plane_annular (ν := ν) hμ e hd (D.localSplit (ν := ν) hμ)

theorem rail_rejoin_of_plane
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    (C : CutData S) {i j : Rails.GuardedPair b L} (hij : i ≤ j) :
    ∃ T, Apart T (S.net.alg j.val.upper) ∧ join T (S.net.alg j.val.upper) =
      (S.net.alg i.val.lower).commutant :=
  D.rejoin_of_split (ν := ν) hμ e hd C (D.localSplit (ν := ν) hμ) hij

end UniqueCFT.Entropy.Planar.Records
end
