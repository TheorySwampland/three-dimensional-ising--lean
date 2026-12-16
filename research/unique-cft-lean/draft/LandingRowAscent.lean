module

public import UniqueCFT.Lattice.Report.Arc.JetSeparation
public import UniqueCFT.Lattice.Report.Profile.WardFor
public import UniqueCFT.Analysis.Rigidity.Ward.RowAscent

/-! Coefficient form of the Ward ascent in an arbitrary marking
space. Projection is checked on the algebraic tensor, before moving
to the induced real operator norms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Differential

open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile (Config Grid site radialCut separation)
open Rigidity.Ward (Kernel Joint generator Flux Contact Split RegularKernel TailKernel)
open scoped Classical TensorProduct

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (δ : Differential A B)
    (H : Type) [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

local notation "X₀" => A ⊗[ℝ] H
local notation "Y₀" => B ⊗[ℝ] H

variable {n m : ℕ} (U : Module.End A X₀) (W : Module.End B Y₀)
    (K₀ : Kernel ι X₀ A) (K₁ : Kernel ι Y₀ B) (K₂ : Kernel (Option ι) Y₀ B)
    (w : Y₀)

local notation "D₀" => generator (Real.log n) m (LinearMap.toContinuousLinearMap (U.restrictScalars ℝ))
local notation "D₁" => generator (Real.log n) m (LinearMap.toContinuousLinearMap (W.restrictScalars ℝ))
local notation "π₁" => δ.projectTensor H

theorem row_ascent (hn : 2 ≤ n) (hsep : ∀ u, δ.project u = 0 → δ.dot u = 0 → u = 0)
    (hproj : ∀ x ∈ (separation ι).region, ∀ v,
      δ.project (K₀ x v) = K₁ x (δ.project.toLinearMap.rTensor H ∘ v))
    (h₁ : Profile.WardFor (Real.log n) m W K₁)
    (h₂ : Profile.WardFor (Real.log n) m W K₂) :
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedGroup B
  let _ := inducedSpace B
  let _ := inducedComplete B
  let _ := inducedGroup X₀
  let _ := inducedSpace X₀
  let _ := inducedGroup Y₀
  let _ := inducedSpace Y₀
  let _ := inducedComplete Y₀
  (∀ x ∈ (separation ι).region, Joint K₀ x) →
  (∀ x ∈ (separation ι).region, Joint K₁ x) →
  (∀ x ∈ (separation (Option ι)).region, Joint K₂ x) →
  ∀ (J : ℝ → Y₀ →L[ℝ] Y₀) (Q : X₀ →L[ℝ] Y₀) (S : Y₀ →L[ℝ] Y₀),
    Flux D₁ J S →
    (∀ u, π₁ (D₀ u) = D₁ (π₁ u)) →
    (∀ u, Q (D₀ u) = D₁ (Q u) + S (π₁ u)) →
    RegularKernel K₂ → TailKernel K₂ → D₁ w = 0 →
    (∀ v (j : ℕ) (y : Grid (ι × Fin 3)), site n j y ∈ (separation ι).region →
      ∀ l : B →ₗ[ℝ] ℝ, Split radialCut (n:ℝ)⁻¹ π₁ Q J K₁ K₂ w (site n j y) v l
        (l (δ.dot (K₀ (site n j y) v)))) →
    (∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ v i, Contact T radialCut (n:ℝ)⁻¹ D₁ S J K₁ K₂ w v i) →
    Profile.WardFor (Real.log n) m U K₀ := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedGroup B
  let _ := inducedSpace B
  let _ := inducedComplete B
  let _ := inducedGroup X₀
  let _ := inducedSpace X₀
  let _ := inducedGroup Y₀
  let _ := inducedSpace Y₀
  let _ := inducedComplete Y₀
  intro _ _ _ _ _ _ _ _ _ _ hk₀ hk₁ hk₂ J Q S hS hp hQ hk ht hw hs hc
  exact hS.row_ascent (E := X₀) (F := Y₀) (V := A) (W := B)
    (A := D₀) (L := K₀) (G := K₁) (K := K₂) (w := w)
    (p := π₁) (π := δ.projectOp) (δ := δ.dotOp) (Q := Q)
    hn hp hQ (δ.separateEqual hsep) hproj hk₀ h₁ hk₁ h₂ hk₂ hk ht hw hs hc

end UniqueCFT.Report.Arc.Differential
end
