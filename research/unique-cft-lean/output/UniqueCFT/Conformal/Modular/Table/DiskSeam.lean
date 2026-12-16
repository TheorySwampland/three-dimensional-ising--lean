module

public import UniqueCFT.Conformal.Modular.Table.Dual
public import UniqueCFT.Lattice.Planar.Pulse
public import UniqueCFT.Lattice.Planar.Rejoin
public import UniqueCFT.Lattice.Planar.Horizontal
public import UniqueCFT.Entropy.Pulse.Reversal.Cover

/-! Outside one null set of radii the measured disk and every
finite pulse arm satisfy the required rejoining identity. All pulse
parameters and the implementing frames may be chosen after the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {S : Geometry.Wedge.System H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    {Ω : H}

include hμ hd

theorem disk_seam (C : CutData S) (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hcy : ∀ U, IsOpen U → U.Nonempty → Cyclic (S.net.alg U) Ω)
    (J : Pulse.Reflection S.net Ω) :
    ∀ᵐ R : ℝ, ∀ h τ k, Speed R h τ k → RailMotion S.net Ω R →
      ∀ u : Frames S.net Ω h τ k, DiskSeam u R := by
  filter_upwards [D.disk_dual (ν := ν) hμ e hd] with R hr
  intro h τ k s V u
  exact s.disk_seam_of_split C (D.propagates (ν := ν) hμ e hd C.covariant)
    (D.horizontal_removal (ν := ν) hμ e hd) hsp (D.plane_cover (ν := ν) hμ e hd R)
    u hcy (D.pulse_cuts (ν := ν) hμ e hd C.covariant C.locality hcy s u)
    (hr s.radius) V J

theorem disk_seam_of_plane (C : CutData S)
    (hcy : ∀ U, IsOpen U → U.Nonempty → Cyclic (S.net.alg U) Ω)
    (J : Pulse.Reflection S.net Ω) :
    ∀ᵐ R : ℝ, ∀ h τ k, Speed R h τ k → RailMotion S.net Ω R →
      ∀ u : Frames S.net Ω h τ k, DiskSeam u R :=
  D.disk_seam (ν := ν) hμ e hd C (D.annular_plane (ν := ν) hμ e hd) hcy J

end UniqueCFT.Entropy.Planar.Records
end
