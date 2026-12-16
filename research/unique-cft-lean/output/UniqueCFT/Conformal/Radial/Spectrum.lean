module

public import UniqueCFT.Conformal.Radial.Eigen
public import UniqueCFT.Conformal.Radial.Compact
public import UniqueCFT.Analysis.CompactBound.Remainder

/-! The actual radial transfer on a conformal scaling tangent has only
finitely many exponents at most the ambient dimension. All times share
the same projections, and the remainder has a strict extra decay rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open CompactBound

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

include hμ hcf

theorem finite_levels (L : ℝ) : (exponents (S hcf.1 1) L).Finite := by
  obtain ⟨_,hf⟩ := S_frame hμ hcf.1 one_pos
  exact finite_exponents
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1)) hf L

theorem projected_modes : ∃ M : LowModes hcf.1, M.part = proj (S hcf.1 1) := by
  let T := S hcf.1 1
  have ht : T.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1)
  have hf : ∀ L, (exponents T L).Finite := finite_levels hμ hcf
  obtain ⟨g,hg,hr⟩ := gap hf 3
  refine ⟨⟨(hf 3).toFinset,?_,proj T,fun d _ => proj_norm T d,
    fun d _ x => mode_of_one hμ hcf (proj_eigen T d x),g,hg,?_⟩,rfl⟩
  · intro d hd
    have he := (hf 3).mem_toFinset.mp hd
    exact ⟨he.1,he.2.1⟩
  · intro t hp x
    exact CompactBound.remainder (S_compact hμ hcf.1 one_pos) ht
      (fun _ _ hx h => eigen_bounds hμ hcf hx h) hp
      (fun _ _ h => mode_of_one hμ hcf h t hp)
      (fun _ => (hf 3).mem_toFinset) hr x

theorem lowModes : Nonempty (LowModes hcf.1) :=
  ⟨(projected_modes hμ hcf).choose⟩

end UniqueCFT.Radial
end
