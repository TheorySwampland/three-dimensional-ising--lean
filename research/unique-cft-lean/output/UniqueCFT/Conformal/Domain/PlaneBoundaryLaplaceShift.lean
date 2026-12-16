module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplaceWord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! Euclidean shifts give damping by the total of the corresponding
original energies. Translation is used pointwise, including when the
remaining word is empty. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

variable {m : ℕ} {t b c : ℝ} {g : RealTest}

theorem pointWave_translate (t : ℝ) (x ξ : Point 2) :
    pointWave x ξ = damping t (ξ 0) * pointWave (x - timeShiftVec 2 t) ξ := by
  unfold pointWave
  simp only [Pi.sub_apply, timeShiftVec, ite_true, Fin.succ_ne_zero, ite_false, sub_zero]
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  rw [damping, damping, damping, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

theorem pointLaplace_shift (t : ℝ) (g : RealTest) (ξ : Point 2) :
    pointLaplace (GNS.shift (timeShiftVec 2 t) g) ξ =
      damping t (ξ 0) * pointLaplace g ξ := by
  unfold pointLaplace
  rw [← integral_const_mul, ← integral_sub_right_eq_self
    (fun x : Point 2 => damping t (ξ 0) * (pointWave x ξ * (g x : ℂ))) (timeShiftVec 2 t)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change pointWave x ξ * (g (x - timeShiftVec 2 t) : ℂ) = _
    rw [pointWave_translate t x, mul_assoc])

theorem wordLaplace_shift (ht : 0 ≤ t) (v : OrderedTest m) (ξ : Config 2 m) :
    wordLaplace (shiftWord ht v) ξ = damping t (totalTail ξ) * wordLaplace v ξ := by
  simp only [wordLaplace, shiftWord, pointLaplace_shift, Finset.prod_mul_distrib]
  unfold damping totalTail
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_neg_distrib]

theorem wordLaplace_insert (hb : 0 < b) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hs : ∀ x ∈ tsupport (g : Point 2 → ℝ), x 0 ∈ Set.Ioo 0 b)
    (v : OrderedTest m) (ξ : Config 2 (m+1)) :
    wordLaplace (insertWord hb hg hs v) ξ =
      pointLaplace g (ξ 0) * (damping b (totalTail (Fin.tail ξ)) * wordLaplace v (Fin.tail ξ)) := by
  rw [← wordLaplace_shift hb.le]
  simp only [wordLaplace, insertWord, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

theorem shifted_insert_laplace (hb : 0 < b) (hc : 0 < c)
    (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hs : ∀ x ∈ tsupport (g : Point 2 → ℝ), x 0 ∈ Set.Ioo 0 b)
    (v : OrderedTest m) {ψ : Test 2 m} (hψ : Matches (orderedSource v) ψ)
    {ξ : Config 2 (m+1)} (hξ : momenta ξ ∈ section43PositiveEnergyRegion 2 (m+1)) :
    section43FourierLaplaceIntegral 2 (m+1)
      ⟨(orderedSource (shiftWord hc.le (insertWord hb hg hs v))).f,
        (orderedSource (shiftWord hc.le (insertWord hb hg hs v))).ordered⟩ (momenta ξ) =
      damping c (ξ 0 0 + totalTail (Fin.tail ξ)) *
        (pointLaplace g (ξ 0) * (damping b (totalTail (Fin.tail ξ)) * physics ψ (Fin.tail ξ))) := by
  rw [laplace_word _ hξ, wordLaplace_shift, wordLaplace_insert, hψ.wordLaplace_eq (tail_positive hξ)]
  congr 2
  exact Fin.sum_univ_succ (fun i => ξ i 0)

end UniqueCFT.GNS.Spectrum.Wick
end
