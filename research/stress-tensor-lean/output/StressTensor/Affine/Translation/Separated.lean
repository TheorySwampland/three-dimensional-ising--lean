module

public import StressTensor.Affine.Translation.Product
public import StressTensor.Affine.Exterior

/-! The conditional eighth moment reduces to a first absolute moment
for an exterior spin probe. A bounded sign test gives the absolute
moment of the noise-integrated score with its low-mode factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)

variable {D T : Finset Site} {ι : Type} [DecidableEq ι] {π : ↥D → ι}
    {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D} {V : Site → Point 2} {C K R : ℝ}
    {f : Space D → ℝ} {G : SpinConfiguration → ℝ}

theorem conditional_one (ν : CriticalState) (D : Finset Site) :
    lpNorm (conditional ν D (fun _ => 1)) 8 ν.val.toMeasure ≤ 1 := by
  refine (lpNorm_mono_real (memLp_const (1:ℝ)) ?_).trans_eq
    (by rw [lpNorm_const' (by norm_num) (by norm_num)]; simp)
  intro σ
  rw [Real.norm_eq_abs, conditional, recordValue, setIntegral_const, smul_eq_mul, mul_one]
  unfold UniqueCFT.Transfer.atom
  by_cases h : ν.val.toMeasure.real
      (UniqueCFT.Entropy.cylinder (UniqueCFT.Entropy.readPattern D σ)) = 0
  · simp [h]
  rw [div_self h, abs_one]

theorem Fourth.absolute (h : Fourth ν b S V π C) (hc : 0 ≤ C)
    (hm : Measurable f) (hf : MemLp (lowReading π b S f) 8 (law ν D)) :
    size ν (spinPair ν b S V π f) ≤ C * lpNorm (lowReading π b S f) 8 (law ν D) := by
  let P := spinPair ν b S V π f
  let g := fun σ => if 0 ≤ P σ then (1:ℝ) else -1
  have hg : SpinLocal D g := by
    intro σ τ he
    simp only [g, P, spinPair_local ν b S V π f σ τ he]
  have he (σ) : g σ * P σ = |P σ| := by
    unfold g
    split
    · rw [abs_of_nonneg (by assumption), one_mul]
    rw [abs_of_neg (lt_of_not_ge (by assumption)), neg_one_mul]
  have hu (σ) : |g σ| = 1 := by unfold g; split <;> simp
  have hu' : |∫ σ, g σ * P σ ∂ν.val.toMeasure| ≤
      C * lpNorm (lowReading π b S f) 8 (law ν D) *
        lpNorm (conditional ν D (fun σ => |g σ|)) 8 ν.val.toMeasure :=
    h.weight hc hm hf (hg.integrable ν.val)
  simp only [he,hu] at hu'
  exact (le_abs_self _).trans (hu'.trans
    (mul_le_of_le_one_right (mul_nonneg hc lpNorm_nonneg) (conditional_one ν D)))

theorem Fourth.separated (h : Fourth ν b S V π C) (hc : 0 ≤ C)
    (hm : Measurable f) (hf : MemLp (lowReading π b S f) 8 (law ν D))
    (hK : 0 ≤ K) (he : Exterior ν K R) (hd : D ⊆ outerBox R)
    (ht : Outside R T) (hg : SpinLocal T G) :
    |∫ σ, spinPair ν b S V π f σ * G σ ∂ν.val.toMeasure| ≤
      K * C * lpNorm (lowReading π b S f) 8 (law ν D) * size ν G := by
  refine (he T ht _ _ ((spinPair_local ν b S V π f).mono hd) hg).trans ?_
  rw [mul_assoc K C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.absolute hc hm hf) hK) (size_nonneg _ _)

end StressTensor.Affine.Translation
end
