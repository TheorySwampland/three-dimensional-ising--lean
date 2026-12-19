module

public import StressTensor.IsingIII.Fluctuation.Coeff
public import StressTensor.IsingIII.Fluctuation.Conditional
public import StressTensor.IsingIII.Fluctuation.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Conversion of signed test samples to a common lower bound on
the mixed difference of the stress sum along many separated pairs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {H : Point 2 → Tensor} {a ε d : ℝ} {ℓ : ℝ × ℝ} {x : Site}

private theorem abs_spin (σ : SpinConfiguration) (x : Site) : |spinValue σ x| = 1 := by
  cases h : σ x <;> simp [spinValue, h]

private theorem pair_lower {c v : ℝ} (hc : 3 * d ≤ |c| * ε)
    (hv : ε ≤ |v|) (σ : SpinConfiguration) (x y : Site) :
    3 * d ≤ |c * v * spinValue σ x * spinValue σ y| := by
  simp only [abs_mul, abs_spin, mul_one]
  exact hc.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

private theorem axis_active (ha : 0 < a) (hH : IsTensorTest H) (hε : 0 < ε)
    (hd : 3 * d ≤ |(-2 / ℓ.1)| * ε) (i : Fin 3)
    (h : Stable (shearEntry H i i) ε a x) : Active (stressSum ℓ H a) d x := by
  refine ⟨x + Pi.single i 1, close_step x i, fun σ => ?_⟩
  rw [mixed_axis ℓ ha hH x i σ]
  apply pair_lower hd
  simp only [Stable, shearEntry, ite_true] at h
  rw [le_abs]
  rcases h with h | h
  · left
    linarith only [hε, h x (close_self x), h _ (close_step x i)]
  · right
    linarith only [hε, h x (close_self x), h _ (close_step x i)]

private theorem face_active (ha : 0 < a) (hH : IsTensorTest H) (hε : 0 < ε)
    (hd : 3 * d ≤ |(-2 / ℓ.2)| * ε) (i j : Fin 3) (hij : i ≠ j)
    (h : Stable (shearEntry H i j) ε a x) : Active (stressSum ℓ H a) d x := by
  refine ⟨x + Pi.single i 1 + Pi.single j 1, close_face x hij, fun σ => ?_⟩
  rw [mixed_face ℓ ha hH x i j hij σ]
  apply pair_lower hd
  simp only [Stable, shearEntry, ite_eq_right hij] at h
  rw [le_abs]
  rcases h with h | h
  · left
    linarith only [hε, h x (close_self x), h _ (close_step x i), h _ (close_step x j),
      h _ (close_face x hij)]
  · right
    linarith only [hε, h x (close_self x), h _ (close_step x i), h _ (close_step x j),
      h _ (close_face x hij)]

/-- Positive density of active pairs for one fixed calibration and window.
The gap is capped at one for the clipped monotone test. -/
theorem active_pairs (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ d D : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < D ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ s : Finset Site, D / a ^ 3 ≤ (s.card : ℝ) ∧
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → apart x y) ∧ ∀ x ∈ s, Active (stressSum ℓ H a) d x := by
  obtain ⟨i, j, ε, D, hε, hDens, hp⟩ := shear_patch hH hs
  let u := |(-2 / ℓ.1)| * ε
  let v := |(-2 / ℓ.2)| * ε
  have hu : 0 < u := mul_pos (abs_pos.mpr (div_ne_zero (by norm_num) hD.ne')) hε
  have hv : 0 < v := mul_pos (abs_pos.mpr (div_ne_zero (by norm_num) hF.ne')) hε
  let d := min 1 (min u v / 3)
  have hd : 3 * d ≤ min u v := by
    linarith only [show d ≤ min u v / 3 from min_le_right _ _]
  refine ⟨d, D, by unfold d; positivity, min_le_left _ _, hDens, ?_⟩
  filter_upwards [hp, self_mem_nhdsWithin] with a hp' ha
  obtain ⟨s, hn, hsep, hst⟩ := hp'
  refine ⟨s, hn, hsep, fun x hx => ?_⟩
  by_cases hij : i = j
  · subst j
    exact axis_active ha hH hε (hd.trans (min_le_left u v)) i (hst x hx)
  exact face_active ha hH hε (hd.trans (min_le_right u v)) i j hij (hst x hx)

end StressTensor.IsingIII.Fluctuation
end
