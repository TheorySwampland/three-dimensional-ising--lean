module

public import UniqueCFT.Lattice.Report.Null.Layer
public import UniqueCFT.Lattice.Report.Null.Continuous

/-! The first coefficient of each deformed marker recovers its
real base. The finite sum of the higher corrections is continuous
in every row, and takes values in the first augmentation layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open TensorProduct
open scoped Classical TensorProduct

variable {A E H : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup H] [Module ℝ H] {m : E →ₗ[ℝ] H}
    {L : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H}

theorem real_continuous (hb : B.Small 1 (L - m.baseChange A))
    (hl : ScalarRead L) (l : H →ₗ[ℝ] ℝ) : Continuous (fun f => l (m f)) := by
  have ha : B.annihilates 1 B.residue.toLinearMap := by
    intro c hc
    rw [pow_one] at hc
    exact hc
  have he (f : E) : coefficient B.residue.toLinearMap (L (1 ⊗ₜ[ℝ] f)) = m f := by
    have hu := Base.coefficient_zero (hb (1 ⊗ₜ[ℝ] f)) ha
    simpa only [LinearMap.sub_apply,map_sub,LinearMap.baseChange_tmul,
      coefficient_tmul,AlgHom.toLinearMap_apply,map_one,one_smul,sub_eq_zero] using hu
  simp_rw [←he]
  exact hl 1 (l.comp (coefficient B.residue.toLinearMap))

variable [FiniteDimensional ℝ H]

theorem real_closed (hb : B.Small 1 (L - m.baseChange A)) (hl : ScalarRead L) :
    IsClosed (LinearMap.ker m : Set E) := by
  let b := Module.finBasis ℝ H
  have he : (LinearMap.ker m : Set E) =
      ⋂ i, {f | b.coord i (m f) = 0} := by
    ext f
    rw [Set.mem_iInter]
    constructor
    · intro hf i
      exact (congrArg (b.coord i) (LinearMap.mem_ker.mp hf)).trans (map_zero _)
    intro hf
    apply LinearMap.mem_ker.mpr
    apply b.ext_elem
    intro i
    exact (show b.coord i (m f) = 0 from hf i).trans (map_zero (b.coord i)).symm
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq (real_continuous hb hl (b.coord i)) continuous_const

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem section_continuous (hl : ScalarRead L) (U : H →ₗ[ℝ] E) :
    ContinuousRows ((U.baseChange A).comp L) := by
  intro c l
  let b := Module.finBasis ℝ H
  have he (x : E) : coefficient l (((U.baseChange A).comp L) (c ⊗ₜ[ℝ] x)) =
      ∑ i, b.coord i (coefficient l (L (c ⊗ₜ[ℝ] x))) • U (b i) := by
    rw [LinearMap.comp_apply,coefficient_baseChange]
    exact (show U _ = _ from (congrArg U (b.sum_repr _)).symm.trans (by
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    (hl c ((b.coord i).comp (coefficient l))).smul continuous_const

theorem defect_rows (hb : B.Small 1 (L - m.baseChange A)) (hl : ScalarRead L)
    (U : H →ₗ[ℝ] E) :
    ContinuousRows ((U.baseChange A).comp (L - m.baseChange A)) :=
  section_continuous (hl.sub (scalarRead_baseChange A (real_continuous hb hl))) U

end UniqueCFT.Report.Null.Truncation
end
