module

public import UniqueCFT.Lattice.Report.Arc.PosteriorInduction
public import UniqueCFT.Lattice.Report.Arc.PosteriorBound
public import UniqueCFT.Lattice.Report.Arc.PosteriorRapid
public import UniqueCFT.Lattice.Report.Arc.Report

/-! The reverse operator at the physical real base and any
compatible finite algebra lift. Its values are independent of the
fine exterior, with uniform rapid convergence for local readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Filter
open scoped Classical TensorProduct Topology

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}
    (hu : Resampling.realPart B q ∈ D.inputs) (ht : T.Matches D q)
    (hc : Resampling.Compatible w a q) (ho : Odd n)

include D hu hc ho

theorem solved_report : Solved w a q (report B D q) :=
  solved_of_estimate D hu (report_matches B D q) hc ho (estimate w a q _)

include ht

theorem solved : Solved w a q T :=
  solved_of_estimate D hu ht hc ho (estimate w a q T)

theorem continuous : ContinuousRows (reverse w a q T) :=
  (solved D hu ht hc ho).continuous

theorem limit (f : A ⊗[ℝ] ↥(localized P.menu.A)) (x e : Site → P.menu.A) (l : A →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (expect w a q T j x e (fun y => eval y f))) atTop
      (𝓝 (l (eval x (reverse w a q T f)))) :=
  (solved D hu ht hc ho).limit f x e l

theorem rapid :
    ∃ M : ℕ, 0 < M ∧ ∀ (l : A →ₗ[ℝ] ℝ) (p : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ j m : ℕ, M*(m+1) ≤ j → ∀ (x e : Site → P.menu.A) (f : ↥(localized P.menu.A)),
      Reads (box m) f.val → (∀ y, |f.val y| ≤ 1) → (1+(j:ℝ))^p *
        |l (expect w a q T j x e (fun y => algebraMap ℝ A (f.val y)) -
          eval x (reverse w a q T (1 ⊗ₜ[ℝ] f)))| ≤ C :=
  (solved D hu ht hc ho).rapid

end UniqueCFT.Report.Arc.Posterior
end

