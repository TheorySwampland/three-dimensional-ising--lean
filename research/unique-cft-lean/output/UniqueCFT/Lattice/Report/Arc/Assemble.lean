module

public import UniqueCFT.Lattice.Report.Arc.Primitive

/-! Reassembling the scalar paths in a finite real basis gives the
density identity before taking any expectations. A normalized
translation-invariant functional then removes the single constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null TensorProduct
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B]

theorem mean_divergence (ℓ : (B ⊗[ℝ] ↥(localized Y)) →ₗ[B] B)
    (ht : ∀ i X, ℓ (shiftA B Y i X) = ℓ X) (Z : Fin 3 → B ⊗[ℝ] ↥(localized Y)) :
    ℓ (divergence Z) = 0 := by
  simp only [divergence,delta,map_sum,map_sub,ht,sub_self,Finset.sum_const_zero]

variable [FiniteDimensional ℝ B] [Fintype Y] {w : Radial.Weight} {a : Y}
    {W : B ⊗[ℝ] ↥(localized Y)}

theorem BracketZero.path (h : BracketZero w a W) :
    ∃ c : B, ∃ Z, W - c • unit B Y = divergence Z := by
  let e := Module.finBasis ℝ B
  let F := fun j => coefficient (e.coord j) W
  have hp (j) : ∃ Z : Fin 3 → ↥(localized Y), F j - (F j).val (fun _ => a) • one Y =
      ∑ i, (shiftMap Y (axis i) (Z i) - Z i) := by
    obtain ⟨r,C,hw,hf,hb⟩ := h (e.coord j)
    exact Path.exists_primitive (F j) hf hw a hb
  choose G hG using hp
  let c j := (F j).val (fun _ => a) • e j
  let Z i := ∑ j, e j ⊗ₜ[ℝ] G j i
  refine ⟨∑ j, c j,Z,?_⟩
  have hh : W - (∑ j, c j) • unit B Y =
      ∑ j, e j ⊗ₜ[ℝ] (F j - (F j).val (fun _ => a) • one Y) := by
    simp only [tmul_sub,← smul_tmul,Finset.sum_sub_distrib]
    rw [show (∑ j, e j ⊗ₜ[ℝ] F j) = W from reassemble e W,unit,smul_tmul',
      smul_eq_mul,mul_one,sum_tmul]
  rw [hh]
  simp only [hG,tmul_sum,tmul_sub,divergence,delta,Z,map_sum,shift_tmul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem BracketZero.divergence (h : BracketZero w a W)
    (ℓ : (B ⊗[ℝ] ↥(localized Y)) →ₗ[B] B) (h1 : ℓ (unit B Y) = 1)
    (ht : ∀ i X, ℓ (shiftA B Y i X) = ℓ X) (hW : ℓ W = 0) :
    ∃ Z, W = Arc.divergence Z := by
  obtain ⟨c,Z,hZ⟩ := h.path
  have hc := congrArg ℓ hZ
  rw [map_sub,map_smul,h1,hW,smul_eq_mul,mul_one,mean_divergence ℓ ht,
    zero_sub,neg_eq_zero] at hc
  rw [hc,zero_smul,sub_zero] at hZ
  exact ⟨Z,hZ⟩

end UniqueCFT.Report.Arc
end
