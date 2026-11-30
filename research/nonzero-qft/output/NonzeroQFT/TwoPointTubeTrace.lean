module

public import NonzeroQFT.RegularityTwoPoint
import NonzeroQFT.OSTensorPower
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The real two-point trace for any unit-mass pair with shrinking supports. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom Set Metric
open scoped Topology ENNReal

/-- At a separated pair, the canonical two-point trace is recovered from
arbitrary shrinking unit-mass smearings, including a reflected left profile. -/
theorem IsProbeTangent.tendsto_unitBumpMoment_twoPoint {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {x : Config 2 2} (hx : Function.Injective x)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (f : ℕ → Fin 2 → RealTest) (hf : ∀ n i, IsUnitBumpAt (f n i) (x i) (r n)) :
    Tendsto (fun n => mixedMoment μ (f n)) atTop (𝓝 (mollifiedDensity μ 2 x)) := by
  obtain ⟨M, hM, repr⟩ := ht.exists_separatedJointRepresentation
  obtain ⟨ρ, hρ, hac⟩ := repr 2
  let K := mollifiedDensity μ 2
  have hKa := hρ.mollifiedDensity_ae_eq hM hac
  have hKm : AEMeasurable K volume := (measurable_separatedJointDensity ρ).aemeasurable.congr hKa.symm
  have hKp : ∀ᵐ z ∂(volume : Measure (Config 2 2)), 0 ≤ K z :=
    hKa.mono fun z hz => by
      change 0 ≤ mollifiedDensity μ 2 z
      rw [hz]
      exact separatedJointDensity_nonneg ρ z
  have hKcont : ContinuousAt K x := (ht.analyticAt_mollifiedDensity_twoPoint hx).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hS : ∀ᶠ z in 𝓝 x, Function.Injective z :=
    (isOpen_setOf_injective_config 2 2).mem_nhds hx
  have hnear : ∀ᶠ z in 𝓝 x, Function.Injective z ∧ dist (K z) (K x) < ε / 2 :=
    hS.and (hKcont.tendsto.eventually (ball_mem_nhds (K x) (half_pos hε)))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  filter_upwards [hr₀.eventually_le_const hδ] with n hn
  let P (z : Config 2 2) : ℝ := ∏ i, f n i (z i)
  let S : Set (Config 2 2) := {z | Function.Injective z}
  have hsupport : Function.support P ⊆ closedBall x (r n) := by
    intro z hz
    rw [closedBall_pi x (hr n).le]
    intro i _
    exact (hf n i).support (fun hi => hz (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  have hsep : ∀ z ∉ S, P z = 0 := by
    intro z hz
    by_contra! hP
    exact hz (hball ((closedBall_subset_closedBall hn) (hsupport hP))).1
  have hcompact : HasCompactSupport P := HasCompactSupport.intro'
    (isCompact_closedBall x (r n)) isClosed_closedBall (Function.support_subset_iff'.mp hsupport)
  have hcont : Continuous P :=
    continuous_finsetProd _ fun i _ => (f n i).continuous.comp (continuous_apply i)
  have hP : Integrable P (volume : Measure (Config 2 2)) :=
    hcont.integrable_of_hasCompactSupport hcompact
  have hPp (z : Config 2 2) : 0 ≤ P z :=
    Finset.prod_nonneg fun i _ => (hf n i).nonneg (z i)
  have hunit : (∫ z, P z) = 1 := by
    unfold P
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [(hf n _).mass, Finset.prod_const_one]
  obtain ⟨T, hT⟩ := exists_realTensor 2 (f n)
  have heq : (T : Config 2 2 → ℂ) = fun z => (P z : ℂ) := funext hT
  have hTc : HasCompactSupport (T : Config 2 2 → ℂ) := by
    rw [heq]
    exact hcompact.comp_left Complex.ofReal_zero
  have hval := hM.apply_realTensor hT
  rw [(hρ.2 T hTc).2, heq, integral_complex_ofReal] at hval
  have hval' : mixedMoment μ (f n) = ∫ z, K z * P z := by
    rw [(Complex.ofReal_injective hval).symm, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsep,
      ← hρ.withDensity_mollifiedDensity hM hac]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hKm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hKp.mono fun z hz => by simp only [ENNReal.toReal_ofReal hz, smul_eq_mul])
  have hdiff (z : Config 2 2) : ‖K z * P z - K x * P z‖ ≤ (ε / 2) * P z := by
    rcases eq_or_ne (P z) 0 with hz | hz
    · simp [hz]
    · have h := (hball ((closedBall_subset_closedBall hn) (hsupport hz))).2
      rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hPp z)]
      exact mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using h.le) (hPp z)
  have hKint : Integrable (fun z => K z * P z) (volume : Measure (Config 2 2)) := by
    refine (hP.const_mul (ε / 2 + ‖K x‖)).mono' (hKm.mul hcont.measurable.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hn := norm_sub_le (K z * P z - K x * P z) (-(K x * P z))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_mul (K x), Real.norm_of_nonneg (hPp z)]
      at hn
    exact hn.trans (by rw [add_mul]; exact add_le_add_left (hdiff z) _)
  change dist (mixedMoment μ (f n)) (K x) < ε
  rw [dist_eq_norm, hval']
  have hconst : (∫ z, K x * P z) = K x := by rw [integral_const_mul, hunit, mul_one]
  rw [← hconst, ← integral_sub hKint (hP.const_mul (K x))]
  refine (norm_integral_le_of_norm_le (hP.const_mul (ε / 2)) (ae_of_all _ hdiff)).trans_lt ?_
  rw [integral_const_mul, hunit, mul_one]
  exact half_lt_self hε

end ConstructiveQFT.Model.Ising3D.ScalingLimit
