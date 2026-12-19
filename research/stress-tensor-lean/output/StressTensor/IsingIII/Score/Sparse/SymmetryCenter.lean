module

public import StressTensor.IsingIII.Score.Sparse.Symmetry
import StressTensor.Reflection.Translate

/-! Exact centering of the sparse template at every positive spacing follows
from the signed permutation action and the lattice spin law alone. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open MeasureTheory UniqueCFT.Mixing

variable {r : ℝ → ℕ} {W : Weight} {a : ℝ}

/-- A centered local reading in the original critical law. Coordinate
exchange identifies all three diagonal means. Their sum vanishes by the
pointwise trace identity. An axial reflection kills each off-diagonal mean. -/
theorem IsLocalWeight.template_centered (h : IsLocalWeight r W) (ν : CriticalState)
    (ℓ : ℝ × ℝ) (ha : 0 < a) (x : Site) (i j : Fin 3) :
    (∫ σ, template ℓ W a σ x i j ∂ν.val.toMeasure) = 0 := by
  have hl (d e : Fin 3) : SpinLocal (box (r a)) (fun σ => template ℓ W a σ 0 d e) := by
    intro σ τ he
    exact congrArg (fun T : Tensor => T d e)
      (h.template_local ℓ ha 0 σ τ (by simpa only [add_zero] using he))
  have ht := (hl i j).integral_translate ν x
  simp only [shiftReading, h.template_translate, zero_add] at ht
  refine ht.trans ?_
  have hperm (g : Cube) (d e : Fin 3) :
      (if g.reverse d then (-1 : ℝ) else 1) * (if g.reverse e then (-1 : ℝ) else 1) *
        (∫ σ, template ℓ W a σ 0 d e ∂ν.val.toMeasure) =
        ∫ σ, template ℓ W a σ 0 (g.axis d) (g.axis e) ∂ν.val.toMeasure := by
    have he (σ : SpinConfiguration) :
        template ℓ W a (fun y => σ (g.site y)) 0 (g.axis d) (g.axis e) =
        (if g.reverse d then (-1 : ℝ) else 1) * (if g.reverse e then (-1 : ℝ) else 1) *
          template ℓ W a σ 0 d e := by
      have hh := h.template_cubic ℓ a σ 0 g.axis g.reverse d e
      rw [show signedSite g.axis g.reverse 0 = 0 from Contact.site_zero g] at hh
      exact hh
    simpa only [he, integral_const_mul] using g.spin ν (hl (g.axis d) (g.axis e))
  by_cases hij : i = j
  · subst j
    have hd (d : Fin 3) : (∫ σ, template ℓ W a σ 0 d d ∂ν.val.toMeasure) =
        ∫ σ, template ℓ W a σ 0 i i ∂ν.val.toMeasure := by
      simpa [Cube.exchange] using hperm (Cube.exchange d i) d d
    have hz : (∑ d, ∫ σ, template ℓ W a σ 0 d d ∂ν.val.toMeasure) = 0 := by
      rw [← integral_finsetSum _ (fun d _ => (hl d d).integrable ν.val)]
      change (∫ σ, (template ℓ W a σ 0).trace ∂ν.val.toMeasure) = 0
      simp only [template_trace, integral_zero]
    simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  apply neg_eq_self.mp
  simpa [Cube.axisReflection, Ne.symm hij] using hperm (Cube.axisReflection i) i j

end StressTensor.IsingIII.Score.Sparse
end
