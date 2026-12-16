module

public import UniqueCFT.Lattice.Planar.Seam
public import UniqueCFT.Lattice.Planar.Unique
public import UniqueCFT.Lattice.Planar.Develop
public import UniqueCFT.Entropy.Planar.Representation

/-! From a lattice scaling limit to the physical net of plane records.
The only identification needed to use these conclusions for a spacetime
net on another Hilbert space is the equality on disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling Geometry.Wedge Geometry.Pulse Pulse Sweep Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ

theorem local_of_limit : PlanarLocal D.net :=
  D.planarLocal (D.split (ν := ν) hμ) hμ

theorem rigid_of_limit : PlanarRigid (vacuum globalGerm μ.toMeasure) D.net :=
  D.rigid_of_split (D.split (ν := ν) hμ) hμ

theorem unique_of_limit (E : Records μ) : D.net = E.net :=
  D.net_unique (D.split (ν := ν) hμ) E

theorem straight_of_limit (r : ℝ) : StraightNet (vacuum globalGerm μ.toMeasure) D.net r :=
  (D.local_of_limit (ν := ν) hμ).straight (norm_vacuum _ _)
    (D.rigid_of_limit (ν := ν) hμ) (D.circleCover_of_limit (ν := ν) hμ r)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {N : Net H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = represent e (D.net (ball z r)))

include hd

/-- A common identification of all open windows, also on a distinct
vacuum Hilbert space. -/
theorem represent_planeNet_eq : planeNet N = represent e ∘ D.openNet := by
  have h := D.planeNet_eq (N := representNet e.symm N)
    (D.circleCover_of_limit (ν := ν) hμ 1) (by
      intro z r hr
      change represent e.symm (N.alg _) = _
      rw [hd z r hr, represent_symm])
  funext A
  have he : represent e.symm (planeNet N A) = D.openNet A := congrFun h A
  rw [Function.comp_apply, ← he]
  exact (represent_symm e.symm _).symm

theorem plane_local : PlanarLocal (planeNet N) := by
  rw [D.represent_planeNet_eq (ν := ν) hμ e hd]
  exact represent_local e (D.openNet_local (D.local_of_limit (ν := ν) hμ))

theorem plane_rigid {Ω : H} (hΩ : e (vacuum globalGerm μ.toMeasure) = Ω) :
    PlanarRigid Ω (planeNet N) := by
  rw [D.represent_planeNet_eq (ν := ν) hμ e hd, ← hΩ]
  exact represent_rigid e (D.openNet_rigid (D.rigid_of_limit (ν := ν) hμ))

theorem plane_cover (r : ℝ) : CircleCover (planeNet N) r := by
  rw [D.represent_planeNet_eq (ν := ν) hμ e hd]
  exact represent_cover e (D.openNet_cover (D.circleCover_of_limit (ν := ν) hμ r))

end UniqueCFT.Entropy.Planar.Records
end
