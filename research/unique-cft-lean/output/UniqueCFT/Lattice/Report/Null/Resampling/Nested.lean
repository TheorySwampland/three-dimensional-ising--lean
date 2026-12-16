module

public import UniqueCFT.Lattice.Report.Null.Resampling.Balance
public import UniqueCFT.Lattice.Report.Null.Resampling.RealTower

/-! Lifting of invisible readings for the finite-algebra conditional
operators. The real null space is identified by pointwise box tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument TensorProduct Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem project_nested (hc : Compatible w a q) : Rapid.Nested (project B w a q) := by
  intro i j hij f
  apply eval_ext
  intro x
  simp only [project_apply]
  exact balance B w a q hc hij x (fun t => eval t f)

def kernelAt (w : Weight) (a : Y) (u : Space Y) : Submodule ℝ ↥(localized Y) :=
  (localRapid Y).kernel (base w a u)

def extended : Submodule A (A ⊗[ℝ] ↥(localized Y)) :=
  ((localRapid Y).tensor A).kernel (project B w a q)

theorem extended_lift (hc : Compatible w a q) :
    ∃ σ : A ⊗[ℝ] ↥(kernelAt w a (realPart B q)) →ₗ[A] A ⊗[ℝ] ↥(localized Y),
      B.Small 1 (σ - (kernelAt w a (realPart B q)).subtype.baseChange A) ∧
      extended B w a q = LinearMap.range σ ∧
      ∀ x, ((localRapid Y).tensor A).Tends
        (fun n => Rapid.partialSum (Rapid.extend A (base w a (realPart B q)))
          (project B w a q) n ((kernelAt w a (realPart B q)).subtype.baseChange A x)) (σ x) := by
  unfold kernelAt extended
  rw [←base_eq w B a q]
  have hn := project_nested B w a q hc
  exact Rapid.lift_invisible ((regular B w a q).nested B hn) hn
    (project_small B w a q) (project_preserves B w a q)

theorem kernelAt_iff {ν : CriticalState} {p₀ : NormalizationTest} {P : Protocol ν p₀}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A] {a : P.menu.A}
    {u : Space P.menu.A} (hu : u ∈ P.states w a) (f : ↥(localized P.menu.A)) :
    f ∈ kernelAt w a u ↔ f.val ∈ invisible (kernel w u) a := by
  let q : ℝ ⊗[ℝ] Space P.menu.A := (1:ℝ) ⊗ₜ[ℝ] u
  have he : realPart ground q = u := by
    rw [realPart]
    simp [q]
  have hh := base_invisible ground w a q (he.symm ▸ hu) f
  rw [base_eq,he] at hh
  exact hh

end UniqueCFT.Report.Null.Resampling
end
