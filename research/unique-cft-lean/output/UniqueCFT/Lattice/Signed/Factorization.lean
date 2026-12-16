module

public import UniqueCFT.Lattice.Signed.Cosh
public import UniqueCFT.Lattice.Signed.Cost
import UniqueCFT.Lattice.Fusion.Leg.Cosh
import UniqueCFT.Lattice.Fusion.Leg.Dose

/-!
# Decoupling the two magnetic normalizations

The individual cosh expectations are uniformly bounded. Ordinary
local mixing then decouples the joint denominator as the aspect
ratio diverges. No convergence of either marginal is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Topology

variable (ν : CriticalState) (p : NormalizationTest)
    {l r : ℝ} {f h : RealTest} {n m : ℕ}

theorem coshMean_bound (hf : WindowTest l r f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → |coshMean ν p n f| ≤ C := by
  obtain ⟨C,hC,hf'⟩ := Fusion.window_cosh_all ν p hf
  refine ⟨C,hC,fun n hn => ?_⟩
  rw [abs_of_nonneg (coshMean_nonneg ν p n f)]
  exact hf' n hn

theorem spinL1_coshReading (n : ℕ) (f : RealTest) :
    spinL1 ν (coshReading ν p n f) = coshMean ν p n f := by
  unfold spinL1 coshMean
  exact integral_congr_ae (Eventually.of_forall fun _ => abs_of_pos (Real.cosh_pos _))

theorem coshReading_on (hn : 0 < n) (hf : WindowTest l r f)
    {D : Finset Site}
    (hD : ∀ i : Site, l * n < (latticeRadius i : ℝ) → (latticeRadius i : ℝ) < r * n → i ∈ D) :
    SpinLocal D (coshReading ν p n f) := by
  intro σ τ he
  apply congrArg Real.cosh
  rw [← Fusion.dose_linear ν p hf hn hD σ,← Fusion.dose_linear ν p hf hn hD τ]
  exact Finset.sum_congr rfl fun i hi => by simp only [spinValue,he i hi]

theorem coshReading_near (hn : 0 < n) (hf : WindowTest 2 3 f) :
    SpinLocal (box (3*n)) (coshReading ν p n f) := by
  apply coshReading_on ν p hn hf
  intro i _ hi
  exact mem_box_iff_latticeRadius_le.mpr (by exact_mod_cast hi.le)

theorem coshReading_far (hm : 0 < m) (hh : WindowTest (1/2) 1 h) :
    SpinLocal (SignedPivot.far m) (coshReading ν p m h) := by
  apply coshReading_on ν p hm hh
  intro i hi hj
  apply SignedPivot.mem_far.mpr
  rw [one_mul] at hj
  have h₁ : latticeRadius i < m := by exact_mod_cast hj
  have h₂ : m < 2 * latticeRadius i := by
    exact_mod_cast (show (m:ℝ) < 2 * latticeRadius i by linarith only [hi])
  omega

theorem tendsto_jointCosh_gap (hf : WindowTest 2 3 f) (hh : WindowTest (1/2) 1 h)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun j => (m j:ℝ) / n j) atTop atTop) :
    Tendsto (fun j => jointCosh ν p (n j) (m j) f h -
      coshMean ν p (n j) f * coshMean ν p (m j) h) atTop (𝓝 0) := by
  obtain ⟨C,hC,hmix⟩ := SignedPivot.exists_shellMix ν
  obtain ⟨U,hU,hu⟩ := Fusion.window_cosh_all ν p hf
  obtain ⟨V,_,hv⟩ := Fusion.window_cosh_all ν p hh
  have ht : Tendsto (fun j => C * SignedPivot.amplitude ν (n j) (m j) * U * V)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (((SignedPivot.amplitude_tendsto ν hn hm).const_mul C).mul_const U).mul_const V
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hmix n m hn hm] with j hj
  have h₁ := hj.near
  have h₂ : 0 < m j := by have := hj.room; omega
  have he := hj.ordinary (coshReading_near ν p h₁ hf) (coshReading_far ν p h₂ hh)
  rw [spinL1_coshReading,spinL1_coshReading] at he
  rw [Real.norm_eq_abs]
  refine he.trans (mul_le_mul ?_ (hv _ h₂) (coshMean_nonneg _ _ _ _) ?_)
  · exact mul_le_mul_of_nonneg_left (hu _ h₁) (mul_nonneg hC.le hj.positive.le)
  · exact mul_nonneg (mul_nonneg hC.le hj.positive.le) hU.le

end UniqueCFT.Mixing
end
