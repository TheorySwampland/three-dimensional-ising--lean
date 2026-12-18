module

public import StressTensor.Affine.Translation.Physical

/-! A constant physical velocity is a sum of the three lattice
translation directions. The magnetic test remains on the original
sample throughout the decomposition. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation

variable {D : Finset Site} {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D}
    {F : Sample D → ℝ} {K s C : ℝ} {v : Point 2}

def scorePair (ν : CriticalState) (b : Site → ℝ) (S : Finset ↥D)
    (F : Sample D → ℝ) (hF : MemLp F 2 (law ν D)) : (Site → Point 2) →ₗ[ℝ] ℝ where
  toFun u := ∫ x, sampleScore ν b S u x * F x ∂law ν D
  map_add' u w := by
    have he (x) : sampleScore ν b S (u+w) x =
        sampleScore ν b S u x + sampleScore ν b S w x := by
      simpa only [add_zero, sampleScore] using score_add ν D b u 0 w 0 (observation b S x)
    have hi (u) : Integrable (fun x => sampleScore ν b S u x * F x) (law ν D) :=
      (sampleScore_l2 ν b S u).integrable_mul hF
    simp only [he, add_mul]
    exact integral_add (hi _) (hi _)
  map_smul' c u := by
    have he (x) : sampleScore ν b S (c • u) x = c * sampleScore ν b S u x := by
      simpa only [smul_zero, sampleScore] using score_smul ν D b u 0 c (observation b S x)
    simp only [he, mul_assoc, integral_const_mul, RingHom.id_apply, smul_eq_mul]

theorem constant_speed (hs : 0 < s) (hK : 0 ≤ K) (hv : ∀ i, |v i| ≤ K*s)
    (L : (Site → Point 2) →ₗ[ℝ] ℝ) (h : ∀ i, |L (translation s i)| ≤ C) :
    |L (fun _ => v)| ≤ 3*K*C := by
  have he : (fun _ : Site => v) = ∑ d : Fin 3, (v d/s) • translation s d := by
    funext i j
    simp [Finset.sum_apply, translation, Pi.single_apply, mul_ite, div_mul_cancel₀ _ hs.ne']
  rw [he, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, K*C := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [map_smul, smul_eq_mul, abs_mul, abs_div, abs_of_pos hs]
      exact mul_le_mul ((div_le_iff₀ hs).mpr (hv d)) (h d) (abs_nonneg _) hK
    _ = _ := by simp [mul_assoc]

theorem constant_pair (hs : 0 < s) (hK : 0 ≤ K) (hv : ∀ i, |v i| ≤ K*s)
    (hF : MemLp F 2 (law ν D))
    (h : ∀ i, |∫ x, sampleScore ν b S (translation s i) x * F x ∂law ν D| ≤ C) :
    |∫ x, sampleScore ν b S (fun _ => v) x * F x ∂law ν D| ≤ 3*K*C :=
  constant_speed hs hK hv (scorePair ν b S F hF) h

end StressTensor.Affine.Translation
end

