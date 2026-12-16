module

public import UniqueCFT.Lattice.Planar.ThickDual
public import UniqueCFT.Lattice.Planar.Horizontal
public import UniqueCFT.Entropy.Pulse.TiltJoin

/-!
# The physical annulus and the geometric rejoining identity

Thick duality is available on the actual planar record space. The
remaining input here is a local type I split between nested windows
on that same space. Both assertions transport to any representation
identifying the individual open disks.
-/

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

theorem annular_of_split (hs : TypeI.LocalSplit D.net) : TypeI.AnnularSplit D.net :=
  TypeI.annularSplit hs (D.thickDual (ν := ν) hμ)

theorem plane_annular
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    (hs : TypeI.LocalSplit D.net) : TypeI.AnnularSplit (planeNet N) := by
  rw [D.represent_planeNet_eq (ν := ν) hμ e hd]
  apply TypeI.AnnularSplit.move
  exact TypeI.AnnularSplit.congr (D.annular_of_split (ν := ν) hμ hs)
    (fun _ ho => (D.openNet_eq ho).symm)

theorem rejoin_of_split
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    (C : CutData S) (hs : TypeI.LocalSplit D.net)
    {i j : Rails.GuardedPair b L} (hij : i ≤ j) :
    ∃ T, Apart T (S.net.alg j.val.upper) ∧ join T (S.net.alg j.val.upper) =
      (S.net.alg i.val.lower).commutant :=
  rejoin_of_plane C (D.propagates (ν := ν) hμ e hd C.covariant)
    (D.horizontal_removal (ν := ν) hμ e hd) (D.plane_annular (ν := ν) hμ e hd hs) hij

end UniqueCFT.Entropy.Planar.Records
end
