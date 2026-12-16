module

public import UniqueCFT.Model.Report.Profile.Residue
public import UniqueCFT.Lattice.Report.Profile.ManyLimit

/-! The residual multilinear form is the original primary correlation
for the unobserved scaling field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel symmetricLevel primaryValue)
open _root_.UniqueCFT.Radial.Mark
open Rigidity.Profile (cell placeGrid)
open scoped TensorProduct Topology RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {A : Type} [CommRing A] [Algebra ℝ A] {b : Base A}

variable {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {J : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] Arc.Local A P.menu.A}
    {C : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) ≃ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf))}
    (hb : 2 ≤ n)
    (hC : ∀ y, coefficient b.residue.toLinearMap (C y) =
      Real.exp (-Real.log (n:ℝ) * 3) • coefficient b.residue.toLinearMap y)
    (hJ : ∀ y, coefficient b.residue.toLinearMap (J y) =
      radialSection hμ hcf hL h.realized 3 (coefficient b.residue.toLinearMap y).val)
    (hℓ : ∀ F, b.residue (ℓ F) =
      ∫ x, (coefficient b.residue.toLinearMap F).val x ∂Lift.table μ hL)

include hb hC hJ hℓ


theorem ManyLimit.residue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {x : Rigidity.Profile.Config ι} {G : (ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) → A}
    (hx : x ∈ (Rigidity.Profile.separation ι).region) (hG : ManyLimit ℓ J C n x G)
    (u : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    b.residue (G u) = primaryValue hμ hcf x (fun i => coefficient b.residue.toLinearMap (u i)) :=
  tendsto_nhds_unique (hG u b.residue.toLinearMap)
    (bundle_limit hμ hcf h hL hb hC hJ hℓ hx u)

end UniqueCFT.Report.Profile
end
