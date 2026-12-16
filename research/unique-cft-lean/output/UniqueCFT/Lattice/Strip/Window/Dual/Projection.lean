module

public import UniqueCFT.Lattice.Strip.Window.Dual.Model
public import UniqueCFT.Lattice.Strip.Window.Single.Prediction

/-! Restriction to the physical plane commutes with the two single-copy
conditional projections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open UniqueCFT.Transfer (germSpace)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
open Submodule

private theorem compressed_projection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P Q : Submodule ℝ H} (h : Q ≤ P)
    [Q.HasOrthogonalProjection] [(Q.comap P.subtype).HasOrthogonalProjection] (x : P) :
    ((Q.comap P.subtype).starProjection x).val = Q.starProjection x.val := by
  symm
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact ((Q.comap P.subtype).orthogonalProjectionOnto x).property
  · intro y hy
    exact (Q.comap P.subtype).starProjection_inner_eq_zero x (⟨y,h hy⟩ : P) hy

private theorem germ_le (μ : FieldLaw) (U : Set ℂ) : germSpace μ U ≤ germSpace μ Set.univ :=
  lpMeas_mono _ (Coupling.localGerm_le_globalGerm _)

theorem projection_act (μ : FieldLaw) (U V : Set ℂ) :
    (exteriorSpace μ U V).starProjection =
      (tensor μ).act (Single.region μ Uᶜ).starProjection (Single.region μ Vᶜ).starProjection := by
  let P := germSpace μ Set.univ
  let Q := germSpace μ Uᶜ
  let R := germSpace μ Vᶜ
  let : ((productSpace Q R).comap (productSpace P P).subtype).HasOrthogonalProjection :=
    inferInstanceAs (exteriorSpace μ U V).HasOrthogonalProjection
  let : (Q.comap P.subtype).HasOrthogonalProjection :=
    inferInstanceAs (Single.region μ Uᶜ).HasOrthogonalProjection
  let : (R.comap P.subtype).HasOrthogonalProjection :=
    inferInstanceAs (Single.region μ Vᶜ).HasOrthogonalProjection
  apply (tensor μ).ext_act
  intro x y
  rw [TensorModel.act_pair]
  apply Subtype.ext
  exact (compressed_projection (productSpace_mono (germ_le μ Uᶜ) (germ_le μ Vᶜ))
    ((tensor μ).pair x y)).trans ((productSpace_project Q R x.val y.val).trans
      (congrArg₂ productVector (compressed_projection (germ_le μ Uᶜ) x).symm
        (compressed_projection (germ_le μ Vᶜ) y).symm))

theorem projection_empty (μ : FieldLaw) :
    (Single.region μ (∅ : Set ℂ)ᶜ).starProjection = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Submodule.starProjection_eq_self_iff.mpr
  change x.val ∈ germSpace μ (∅ : Set ℂ)ᶜ
  rw [Set.compl_empty]
  exact x.property

end UniqueCFT.StripWindow.Germ
end

