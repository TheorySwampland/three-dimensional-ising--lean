module

public import UniqueCFT.Model.Report.Null.MarkScalar
public import UniqueCFT.Model.Report.Null.MarkProduct
public import UniqueCFT.Lattice.Report.Profile.Residue
public import UniqueCFT.Lattice.Report.Profile.PairLimit

/-! Reduction of formal correlations to the actual unperturbed
posterior averages, including the normalized form at unit distance. -/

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

private def pairPoint : Points := fun z => if z.1 = 0 then 0 else unitPoint z.2

private theorem gap_pairPoint : gap pairPoint = 1 := by
  norm_num [gap,point,pairPoint,radius,unitPoint,Fin.sum_univ_succ]

private theorem mark_zero (n j : ℕ) : mark (cell n j pairPoint) 0 = 0 := by
  funext k
  simp [mark,cell,pairPoint]

private theorem mark_one (n j : ℕ) : mark (cell n j pairPoint) 1 = cell n j unitPoint := by
  funext k
  simp [mark,cell,pairPoint]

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

theorem PairLimit.residue {H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A}
    (hH : PairLimit ℓ J C n unitPoint H) (u v : (A ⊗[ℝ] ↥(scalarLevel hμ hcf))) :
    b.residue (H u v) = ⟪coefficient b.residue.toLinearMap u,
      coefficient b.residue.toLinearMap v⟫ := by
  let a := coefficient b.residue.toLinearMap u
  let d := coefficient b.residue.toLinearMap v
  have hx : point pairPoint 1 ≠ point pairPoint 0 := by
    intro he
    have ht := gap_pairPoint
    simp [gap,he,radius] at ht
  have ht := section_limit hμ hcf h hL a.property.1 a.property.2 d.property.1 d.property.2 hb hx
  rw [gap_pairPoint,one_pow,div_one] at ht
  refine tendsto_nhds_unique (hH u v b.residue.toLinearMap) (ht.congr fun j => ?_)
  rw [AlgHom.toLinearMap_apply,pairSample_residue hn hC
    (U := (radialSection hμ hcf hL h.realized 3).comp (symmetricLevel hμ hcf 3).subtype)
    hℓ hJ,scaled,sectionPair,tableKernel,mark_zero,mark_one]
  have hz (x : Site → P.menu.A) : Projection.shift 0 x = x := by
    funext i
    simp [Projection.shift]
  simp only [hz]
  rfl

theorem bundle_limit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {x : Rigidity.Profile.Config ι} (hx : x ∈ (Rigidity.Profile.separation ι).region)
    (u : ι → (A ⊗[ℝ] ↥(scalarLevel hμ hcf))) :
    Tendsto (fun j => b.residue (ℓ (Arc.Far.bundle (fun i => shiftA A P.menu.A
      (placeGrid (cell n j x) i) (J ((C.symm.toLinearMap^j) (u i)))))))
      atTop (𝓝 (primaryValue hμ hcf x (fun i => coefficient b.residue.toLinearMap (u i)))) := by
  refine (product_limit hμ hcf h hL hb hx
    (fun i => coefficient b.residue.toLinearMap (u i))).congr fun j => ?_
  rw [bundle_residue hn hC
    (U := (radialSection hμ hcf hL h.realized 3).comp (symmetricLevel hμ hcf 3).subtype)
    hℓ hJ]
  rfl

end UniqueCFT.Report.Profile
end
