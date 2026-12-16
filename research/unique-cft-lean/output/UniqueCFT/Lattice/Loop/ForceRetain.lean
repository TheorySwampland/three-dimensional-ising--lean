module

public import UniqueCFT.Lattice.Loop.ForceTip
public import UniqueCFT.Selection.PotentialRetain

/-! The raw straight-arm tail, before subtracting the strip signal.
Its angular average returns the exact retained lattice slope plus a
positive reserve. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep FiniteArm

variable (ν : CriticalState) {α β p ε C η : ℝ}

def straightTail (β s : ℝ) :=
  ∫ θ in Ioo (β/2) (π/2), Inner.fullProfile (planeEntropy ν) (exp s) θ

def tailMean (α β t : ℝ) :=
  ∫ z, outside β z.2 * capSignal ν α t z ∂capLaw

theorem tail_finite (hα : 0 < α) (β t : ℝ) :
    Integrable (fun z => outside β z.2 * capSignal ν α t z) capLaw := by
  apply cap_finite ν (D := 1) _ hα _ t
  · unfold outside
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  · intro θ _
    unfold outside
    split <;> simp

theorem tailMean_eq (hα : 0 < α) (hb : 0 < β) (t : ℝ) :
    Weighted α (straightTail ν β) t ∧ tailMean ν α β t = smooth α (straightTail ν β) t := by
  have he (v : ℝ) : (∫ θ in Ioo 0 (π/2), outside β θ * capSignal ν α t (v, θ)) =
      timeKernel α v * straightTail ν β (t+v) := by
    have hs := Ioo_subset_Ioo_left (b := π / 2) (half_pos hb).le
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hs,
      straightTail, ←integral_const_mul]
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      simp only [outside,ite_eq_left hθ.1,one_mul,capSignal]
    · intro θ hθ
      rw [outside,ite_eq_right (fun h => hθ.2 ⟨h,hθ.1.2⟩),zero_mul]
  have hi := tail_finite ν hα β t
  refine ⟨hi.integral_prod_left.congr (.of_forall he),?_⟩
  rw [tailMean,integral_prod _ hi]
  exact integral_congr_ae (.of_forall he)

theorem retained_finite (hα : 0 < α) (hr : Reserve p C η)
    (he : ε ∈ Ioc 0 η) (t : ℝ) :
    Integrable (fun z => Inner.retainedCut p ε (reserve p C ε) z.2 * capSignal ν α t z)
      capLaw :=
  cap_finite ν (D := 1) (Inner.measurable_retainedCut _ _ _) hα
    (fun _ hθ => Inner.retainedCut_bounds hr.power.le he.1 hθ.1.le (hr.bounds he).1
      ((hr.bounds he).2.trans (by norm_num))) t

theorem retained_eq (hα : 0 < α) (hr : Reserve p C η) (he : ε ∈ Ioc 0 η) (t : ℝ) :
    (∫ z, Inner.retainedCut p ε (reserve p C ε) z.2 * capSignal ν α t z ∂capLaw) =
      retainedReading ν α p C ε t := by
  rw [integral_prod _ (retained_finite ν hα hr he t)]
  simp only [retainedReading,cutReading,smooth,retainedSlope_profile ν hr he,capSignal,
    mul_left_comm (Inner.retainedCut _ _ _ _) (timeKernel α _),integral_const_mul]

theorem tailMean_average (hα : 0 < α) (hr : Reserve p C η) (hp : p < 1)
    (he : ε ∈ Ioc 0 η) (t : ℝ) :
    IntegrableOn (fun u => workDensity p u * tailMean ν α (ε*u) t) (Ioc 0 1) ∧
    retainedReading ν α p C ε t + (reserve p C ε - p) * capMean ν α p ε t ≤
      ∫ u in Ioc 0 1, workDensity p u * tailMean ν α (ε*u) t := by
  rw [←retained_eq ν hα hr he]
  exact retained_average hr.power hp he.1 (capSignal_measurable ν α t) measurable_snd
    (capSignal_integrable ν hα t) (capSignal_nonneg ν hα t)
    (retained_finite ν hα hr he t) (capMean_integrable ν hα hr.power he.1 t)

end UniqueCFT.Selection.Loop
end
