module

public import StressTensor.IsingIII.Deformation.Measure
import StressTensor.IsingIII.Deformation.Jacobian
import StressTensor.IsingIII.Deformation.Support
import UniqueCFT.Analysis.Newton
import Mathlib.Tactic.Ring

/-! Transform the two magnetic windows back to their original supports.
The pullback weights remove the Jacobians, leaving the two-point ratio
as a multiplier of the original magnetic density. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation

open MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (wardProduct tsupport_wardProduct integral_wardProduct
  hasCompactSupport_wardProduct radius_sub_pos)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ c d : ℝ} {F : Change} {f g u w : RealTest}

private def density (Δ : ℝ) (f g : RealTest) (x : Config 2 2) : ℝ :=
  radius (x 0 - x 1) ^ (-2 * Δ) * wardProduct ![f,g] x

private theorem distinct (hsep : Disjoint (tsupport ⇑f) (tsupport ⇑g))
    {x : Config 2 2} (hx : x ∈ tsupport (wardProduct ![f,g])) : x 0 ≠ x 1 :=
  Set.disjoint_iff_forall_ne.mp hsep (tsupport_wardProduct _ hx 0) (tsupport_wardProduct _ hx 1)

private theorem density_integral (h : IsMagneticCFTLimit ν z μ R Δ)
    (hc : IsCompactFamily ![f,g]) (hs : Disjoint (tsupport ⇑f) (tsupport ⇑g)) :
    Integrable (density Δ f g) volume ∧ (∫ x, density Δ f g x) = mixedMoment μ ![f,g] := by
  obtain ⟨K,hK,_,ht⟩ := h.2.2.1.2
  have hinj (x : Config 2 2) (hx : x ∈ tsupport (wardProduct ![f,g])) :
      Function.Injective x := by
    have hn := distinct hs hx
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · rfl
  have he : density Δ f g = fun x => K 2 x * wardProduct ![f,g] x := by
    funext x
    by_cases hx : x ∈ tsupport (wardProduct ![f,g])
    · have exh : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
      rw [density, (congrArg (K 2) exh).trans (ht _ _ (distinct hs hx))]
    simp [density, image_eq_zero_of_notMem_tsupport hx]
  rw [he]
  exact integral_wardProduct hK (hasCompactSupport_wardProduct hc) hinj

private theorem density_pull (Δ : ℝ) (hs : Disjoint (tsupport ⇑f) (tsupport ⇑g))
    (hu : F.Pulls f u) (hw : F.Pulls g w) (x : Config 2 2) :
    (∏ i, |(fderiv ℝ F.φ (x i)).det|) * density Δ u w (F.φ ∘ x) =
      F.ratio Δ (x 0) (x 1) * density Δ f g x := by
  calc
    _ = (|(fderiv ℝ F.φ (x 0)).det| * F.weight (F.φ (x 0))) *
        (|(fderiv ℝ F.φ (x 1)).det| * F.weight (F.φ (x 1))) *
        radius (F.φ (x 0) - F.φ (x 1)) ^ (-2 * Δ) * wardProduct ![f,g] x := by
      simp only [density, wardProduct, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Function.comp_apply]
      rw [hu, hw, F.φ.symm_apply_apply, F.φ.symm_apply_apply]
      ring
    _ = _ := by
      rw [F.jac_cancel, F.jac_cancel, density]
      by_cases hx : x ∈ tsupport (wardProduct ![f,g])
      · have hn := distinct hs hx
        have hp := radius_sub_pos hn
        have hq := radius_sub_pos (F.φ.injective.ne hn)
        rw [Change.ratio, Real.div_rpow hq.le hp.le, ← mul_assoc,
          mul_assoc (F.a _ * F.a _) (_ / _), div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne']
      simp [image_eq_zero_of_notMem_tsupport hx]

/-- After changing both variables, the difference of the two moments is
weighted by the ratio minus one against the original positive density. -/
theorem mean_gap (h : IsMagneticCFTLimit ν z μ R Δ)
    (hcompact : IsCompactFamily ![f,g]) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hsep : Disjoint (tsupport ⇑f) (tsupport ⇑g)) (hu : F.Pulls f u) (hw : F.Pulls g w)
    (hr : ∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑g, c ≤ d * (F.ratio Δ x y - 1)) :
    c * mixedMoment μ ![f,g] ≤ d * (mixedMoment μ ![u,w] - mixedMoment μ ![f,g]) := by
  have hc : IsCompactFamily ![u,w] := by
    intro i
    fin_cases i
    · exact hu.compact (hcompact 0)
    · exact hw.compact (hcompact 1)
  obtain ⟨hi,hm⟩ := density_integral h hcompact hsep
  obtain ⟨hj,hn⟩ := density_integral h hc (hu.disjoint hw hsep)
  have ht := F.integral_config hj
  simp_rw [density_pull Δ hsep hu hw] at ht
  rw [← hm, ← hn, ← ht.2, ← integral_sub ht.1 hi, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hi.const_mul c) ((ht.1.sub' hi).const_mul d)
  intro x
  change c * density Δ f g x ≤
    d * (F.ratio Δ (x 0) (x 1) * density Δ f g x - density Δ f g x)
  by_cases hx : x ∈ tsupport (wardProduct ![f,g])
  · have hp : 0 ≤ density Δ f g x := by
      rw [density, wardProduct, Fin.prod_univ_two]
      exact mul_nonneg (Real.rpow_pos_of_pos (radius_sub_pos (distinct hsep hx)) _).le
        (mul_nonneg (hf _) (hg _))
    rw [← sub_one_mul, ← mul_assoc]
    have hs := tsupport_wardProduct _ hx
    exact mul_le_mul_of_nonneg_right (hr _ (hs 0) _ (hs 1)) hp
  simp [density, image_eq_zero_of_notMem_tsupport hx]

end StressTensor.IsingIII.Deformation
end
