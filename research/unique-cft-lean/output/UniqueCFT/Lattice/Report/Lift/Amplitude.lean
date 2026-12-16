module

public import UniqueCFT.Lattice.Report.Lift.Neighborhood
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! Measure a signed direction by the largest of its individual
letter norms and its signed magnetic norm. This is the exact norm
carried by the two simultaneous physical contraction estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {K H : Kernel P.menu.A} {z d : ℝ}

def axis (P : Protocol ν p) (o : Option P.menu.A) (b : P.menu.A) : ℝ :=
  match o with
  | none => P.menu.mark b
  | some y => if b = y then 1 else 0

theorem axis_le (P : Protocol ν p) (o : Option P.menu.A) (b : P.menu.A) :
    |axis P o b| ≤ 1 := by
  cases o with
  | none => exact (P.menu.unit _).le
  | some y => simp only [axis]; split <;> simp

theorem mean_axis (q : Law P.menu.A) (b : P.menu.A) :
    q.mean (axis P (some b)) = q.mass b := by simp [Law.mean,axis]

theorem Within.axis (h : Within P μ K H d) (o : Option P.menu.A) :
    (∫ X, ((K X).mean (Lift.axis P o) - (H X).mean (Lift.axis P o))^2 ∂μ.toMeasure) ≤ d^2 := by
  cases o with
  | none => exact h.mark
  | some b => simpa only [mean_axis] using h.mass b

namespace Direction

variable (L : Direction P i)

def along (o : Option P.menu.A) (X : TemperedField) :=
  ∑ b, L.val b X * axis P o b

theorem along_some (b : P.menu.A) (X : TemperedField) :
    L.along (some b) X = L.val b X := by simp [along,axis]

theorem along_bounded (o : Option P.menu.A) :
    ∃ C > (0:ℝ), ∀ X, |L.along o X| ≤ C := by
  obtain ⟨B,hB⟩ := L.bounded
  have hp : 0 ≤ B := (abs_nonneg _).trans (hB (((P.menu.rule i).sensor.read 0).nonempty.some) 0)
  refine ⟨1 + ∑ _ : P.menu.A, B,by positivity,?_⟩
  intro X
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply Finset.sum_le_sum
  intro b _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (axis_le P o b)).trans (hB b X)

def amplitude (μ : FieldLaw) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun o => Real.sqrt (∫ X, (L.along o X)^2 ∂μ.toMeasure))

theorem along_le (μ : FieldLaw) (o : Option P.menu.A) :
    Real.sqrt (∫ X, (L.along o X)^2 ∂μ.toMeasure) ≤ L.amplitude μ :=
  Finset.le_sup' (f := fun u => Real.sqrt (∫ X, (L.along u X)^2 ∂μ.toMeasure))
    (Finset.mem_univ o)

theorem amplitude_nonneg (μ : FieldLaw) : 0 ≤ L.amplitude μ :=
  (Real.sqrt_nonneg _).trans (L.along_le μ none)

theorem along_square (μ : FieldLaw) (o : Option P.menu.A) :
    (∫ X, (L.along o X)^2 ∂μ.toMeasure) ≤ (L.amplitude μ)^2 :=
  (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (L.along_le μ o) 2)

theorem amplitude_le (hd : 0 ≤ d)
    (h : ∀ o, (∫ X, (L.along o X)^2 ∂μ.toMeasure) ≤ d^2) : L.amplitude μ ≤ d :=
  Finset.sup'_le _ _ fun o _ => (Real.sqrt_le_iff.mpr ⟨hd,h o⟩)

theorem vector_le (μ : FieldLaw) (y : P.menu.A) : ‖L.vector μ y‖ ≤ L.amplitude μ := by
  apply le_of_sq_le_sq _ (L.amplitude_nonneg μ)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply le_trans _ (L.along_square μ (some y))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [L.vector_ae μ y] with X hX
  simp only [hX,Real.inner_apply,along_some,sq]

theorem amplitude_bound (μ : FieldLaw) :
    (∑ y, ‖L.vector μ y‖) ≤ (Fintype.card P.menu.A:ℝ) * L.amplitude μ := by
  apply (Finset.sum_le_sum fun y _ => L.vector_le μ y).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Direction

theorem Permitted.mean (L : Direction P i) (h : Permitted K L z)
    (o : Option P.menu.A) (X : TemperedField) :
    (perturb K L z X).mean (axis P o) - (K X).mean (axis P o) = z * L.along o X := by
  simp only [Law.mean,h.mass,Direction.along,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Permitted.within (L : Direction P i) (h : Permitted K L z) (μ : FieldLaw) :
    Within P μ (perturb K L z) K (|z| * L.amplitude μ) := by
  have he (o : Option P.menu.A) :
      (∫ X, ((perturb K L z X).mean (axis P o) - (K X).mean (axis P o))^2 ∂μ.toMeasure) ≤
        (|z| * L.amplitude μ)^2 := by
    simp only [h.mean L o,mul_pow,integral_const_mul,sq_abs]
    exact mul_le_mul_of_nonneg_left (L.along_square μ o) (sq_nonneg _)
  exact ⟨he none,fun b => by simpa only [mean_axis] using he (some b)⟩

end UniqueCFT.Report.Lift
end
