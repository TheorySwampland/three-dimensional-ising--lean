module

public import StressTensor.Affine.Norm.Sum
import StressTensor.Affine.Partition.Main
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The root mean square cost of the full report is at most the number
of patches times the cost of one patch. The same mask is kept throughout
the sum, so there is no need for independence of patches. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {D : Finset Site} {b : Site → ℝ}

theorem homogeneous {ρ : Measure (Space D)} {x : Site} {s : ℕ} {l H C L : ℝ}
    (h : ∀ w : Site → Point 2, (∀ i d, |w i d| ≤ H*s) →
      (∀ i j d, |w i d-w j d| ≤ H*latticeRadius (i-j)) →
      (∀ i, l*s/2 ≤ latticeRadius (i-x) → w i = 0) →
      L2Bound ρ (score ν D b w 0) C)
    (hL : 0 ≤ L) {u : Site → Point 2} (hu : ∀ i d, |u i d| ≤ H*L*s)
    (hd : ∀ i j d, |u i d-u j d| ≤ H*L*latticeRadius (i-j))
    (hz : ∀ i, l*s/2 ≤ latticeRadius (i-x) → u i = 0) :
    L2Bound ρ (score ν D b u 0) (L*C) := by
  rcases hL.eq_or_lt with he | hp
  · have he' : u = 0 := by
      funext i d
      exact abs_nonpos_iff.mp (by simpa only [← he, mul_zero, zero_mul] using hu i d)
    rw [← he, zero_mul, he']
    exact (L2Bound.zero ρ).congr (.of_forall fun y => (score_null ν D b y).symm)
  have hw : L2Bound ρ (score ν D b (L⁻¹ • u) 0) C := by
    apply h
    · intro i d
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp,
        inv_mul_le_iff₀ hp]
      exact (hu i d).trans_eq (by ring)
    · intro i j d
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_inv, abs_of_pos hp,
        inv_mul_le_iff₀ hp]
      exact (hd i j d).trans_eq (by ring)
    · intro i hi
      rw [Pi.smul_apply, hz i hi, smul_zero]
  have hh := hw.const_mul L
  rw [abs_of_pos hp] at hh
  exact hh.congr (.of_forall fun y => by
    change L * score ν D b (L⁻¹ • u) 0 y = _
    rw [← score_scalar, smul_inv_smul₀ hp.ne'])

variable {dmax : ℝ}

theorem global_of_local (h : LocalBound ν dmax) : GlobalBound ν dmax := by
  obtain ⟨l, hl, hl', h⟩ := h
  obtain ⟨H, K, hH, hK, hp⟩ := Partition.partition l hl hl'
  obtain ⟨C, hC, hc⟩ := h H hH
  refine ⟨K*C, by positivity, ?_⟩
  filter_upwards [hp, hc] with s hs hb
  intro M hM o D hD b hB T L hL v hv hd
  obtain ⟨J, u, hJ, hsum, hu, hd', hz⟩ := hs M hM o D hD L hL v hv hd
  have hh := sum_l2 ν D b J u hsum fun x hx =>
    homogeneous (hb D b hB x T) hL (hu x hx) (hd' x hx) (hz x hx)
  exact hh.mono ((mul_le_mul_of_nonneg_right hJ
    (mul_nonneg hL hC.le)).trans_eq (by ring))

theorem translation_of_global (h : GlobalBound ν dmax) : TranslationBound ν dmax := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with s hs
  intro M hM o D hD b hb T d
  have hu (i : Site) (_ : (latticeRadius (i-o) : ℝ) ≤ (M+1)*s) (j : Fin 3) :
      |Translation.translation s d i j| ≤ 1*s := by
    by_cases h : j = d <;> simp [Translation.translation, h]
  have hd (i j : Site) (_ : (latticeRadius (i-o) : ℝ) ≤ (M+1)*s)
      (_ : (latticeRadius (j-o) : ℝ) ≤ (M+1)*s) (k : Fin 3) :
      |Translation.translation s d i k - Translation.translation s d j k| ≤
        1*latticeRadius (i-j) := by simp [Translation.translation]
  simpa only [mul_one] using
    hs M hM o D hD b hb T 1 zero_le_one (Translation.translation s d) hu hd

end StressTensor.Affine.Norm
end
