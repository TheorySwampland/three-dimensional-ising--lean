module

public import UniqueCFT.Conformal.Probe.Local
public import UniqueCFT.Conformal.Probe.Moment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! A local logarithmic estimate requiring only the kernel estimates,
the spatial realization and a moment of the actual input. A matched
input requires no extra estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture.LocalExperiment

open MeasureTheory Filter Probe Collision

variable {X I ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure] {U : Set X} [IsFiniteMeasure (μ.restrict U)]
  {ν : Measure X} [SigmaFinite ν]
  {l : Filter ι} {E B F Ω Ω' κ : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)] [∀ i, Fintype (κ i)]
  [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
  (e : ∀ i, LocalExperiment (E i) (B i) (F i) (Ω i) (Ω' i))
  {ξ : ∀ i, Ω i → X → ℝ} {h : ι → ℝ} {axis : I → X}
  {g : X → ℝ → X} {v : ℝ → X → I → ℝ}

section Varying

variable {u w : ι → X → ℝ}
  {s : Regime} {H J C c K W δ p : ℝ}
  (hest : KernelEstimates l (fun i => (e i).outsideLaw) (fun i => (e i).prior)
    ξ μ ν U h axis g v s H J C c K)
  (hu : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |u i x| ≤ W)
  (hv : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |w i x| ≤ W)
  (hsp : ∀ᶠ i in l, (e i).Spatial (μ.restrict U)
    (profile (ξ i) g (u i) 0) (profile (ξ i) g (w i) 1))
  (hr : amplification p ^ 2 * (W ^ 2 * kernelRatio s J C) ≤ 1 / 2)

include hest hu hv hsp hr

omit [BorelSpace X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
/-- Both endpoint posteriors are controlled by the very same window
that enters the spatial derivative estimate. -/
theorem endpoint_moments_of_windows (hp : 1 ≤ p) :
    ∀ᶠ i in l,
      (RpowBound (e i).reference ((e i).firstAt (amplification p)) 2 2 ∧
       RpowBound (e i).reference (e i).first p 2 ∧
       RpowBound (e i).reference (e i).first (-p) 2) ∧
      (RpowBound (e i).reference ((e i).lastAt (amplification p)) 2 2 ∧
       RpowBound (e i).reference (e i).last p 2 ∧
       RpowBound (e i).reference (e i).last (-p) 2) := by
  filter_upwards [hest.signal, hest.window, hsp, hu, hv] with i mξ hw hs hui hvi
  exact ⟨hs.first.moments_of_small_window (e i).measurable_prior
    (e i).prior_nonneg (e i).prior_sum mξ hest.jacobian hest.dose hest.moment
    hest.constant hw (fun n => hest.endpoint n 0 (Set.left_mem_Icc.mpr zero_le_one))
    hui hs.first_measurable hp hr,
    hs.last.moments_of_small_window (e i).measurable_prior
    (e i).prior_nonneg (e i).prior_sum mξ hest.jacobian hest.dose hest.moment
    hest.constant hw (fun n => hest.endpoint n 1 (Set.right_mem_Icc.mpr zero_le_one))
    hvi hs.last_measurable hp hr⟩

variable [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  (hw : 1 ≤ W) (hH : 0 ≤ H) (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict U, |u i x - w i x| ≤ H)
  (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p)

include hw hH hd hδ hδ' hp

/-- The only independent density estimate here concerns the true
input. The displayed bound is independent of the size of the lattice. -/
theorem log_change_of_windows (b : ∀ i, OrthonormalBasis (κ i) ℝ (F i))
    (hi : ∀ᶠ i in l, RpowBound (e i).reference (e i).input p 2) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (logMomentFactor δ (1 + 2) *
        (Real.sqrt (2 * (1 + kernelFactor s (Fintype.card I)) /
          (1 - (2 * W) ^ 2 * kernelRatio s J C)) * H) ^ (1 - δ)) := by
  have hp' : 4 ≤ p := le_trans ((le_div_iff₀ hδ).mpr (by linarith)) hp
  have hq : 1 ≤ p := by linarith
  have ha : (2 : ℝ) ^ 2 ≤ amplification p ^ 2 := by
    rw [amplification_sq (by linarith)]
    calc
      _ ≤ 1 + (3 : ℝ) ^ 2 / 8 * 4 * (4 + 2) := by norm_num
      _ ≤ _ := by gcongr; exact Real.pi_gt_three.le
  have hsmall : (2 * W) ^ 2 * kernelRatio s J C < 1 := by
    rw [mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha
      (mul_nonneg (sq_nonneg _) (mul_nonneg hest.jacobian (sq_nonneg _)))).trans_lt
      (hr.trans_lt (by norm_num))
  have he := endpoint_moments_of_windows e hest hu hv hsp hr hq
  exact log_change_of_kernels e b hest hw hH hu hv hd hsp hsmall
    (amplification_gt_one (zero_lt_one.trans_le hq)) zero_le_two hδ hδ' hp
    (he.mono fun _ h => ⟨h.1.1, h.2.1⟩)
    ((he.and hi).mono fun _ h => ⟨h.1.1.2.2, h.1.2.2.2, h.2⟩)

/-- If either endpoint is the actual input, the same window supplies
all three required moments. -/
theorem log_change_of_matched_windows (b : ∀ i, OrthonormalBasis (κ i) ℝ (F i))
    (hi : ∀ᶠ i in l, (e i).input = (e i).first ∨ (e i).input = (e i).last) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (logMomentFactor δ (1 + 2) *
        (Real.sqrt (2 * (1 + kernelFactor s (Fintype.card I)) /
          (1 - (2 * W) ^ 2 * kernelRatio s J C)) * H) ^ (1 - δ)) := by
  apply log_change_of_windows e hest hu hv hsp hr hw hH hd hδ hδ' hp b
  have hp' : 1 ≤ p := le_trans ((le_div_iff₀ hδ).mpr (by linarith)) hp
  filter_upwards [endpoint_moments_of_windows e hest hu hv hsp hr hp', hi] with i hm he
  rcases he with he | he
  · rw [he]
    exact hm.1.2.1
  · rw [he]
    exact hm.2.2.1

end Varying

section Fixed

variable {u w : X → ℝ}
  {s : Regime} {H J C c K W δ p : ℝ}
  (hest : KernelEstimates l (fun i => (e i).outsideLaw) (fun i => (e i).prior)
    ξ μ ν U h axis g v s H J C c K)
  (hu : ∀ᵐ x ∂μ.restrict U, |u x| ≤ W) (hv : ∀ᵐ x ∂μ.restrict U, |w x| ≤ W)
  (hsp : ∀ᶠ i in l, (e i).Spatial (μ.restrict U)
    (profile (ξ i) g u 0) (profile (ξ i) g w 1))
  (hr : amplification p ^ 2 * (W ^ 2 * kernelRatio s J C) ≤ 1 / 2)

include hest hu hv hsp hr

omit [BorelSpace X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
/-- Both endpoint posteriors are controlled by the very same window
that enters the spatial derivative estimate. -/
theorem endpoint_moments_of_window (hp : 1 ≤ p) :
    ∀ᶠ i in l,
      (RpowBound (e i).reference ((e i).firstAt (amplification p)) 2 2 ∧
       RpowBound (e i).reference (e i).first p 2 ∧
       RpowBound (e i).reference (e i).first (-p) 2) ∧
      (RpowBound (e i).reference ((e i).lastAt (amplification p)) 2 2 ∧
       RpowBound (e i).reference (e i).last p 2 ∧
       RpowBound (e i).reference (e i).last (-p) 2) :=
  endpoint_moments_of_windows e (u := fun _ => u) (w := fun _ => w)
    hest (Eventually.of_forall fun _ => hu) (Eventually.of_forall fun _ => hv) hsp hr hp

variable [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  (hw : 1 ≤ W) (hH : 0 ≤ H) (hd : ∀ᵐ x ∂μ.restrict U, |u x - w x| ≤ H)
  (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p)

include hw hH hd hδ hδ' hp

/-- The only independent density estimate here concerns the true
input. The displayed bound is independent of the size of the lattice. -/
theorem log_change_of_window (b : ∀ i, OrthonormalBasis (κ i) ℝ (F i))
    (hi : ∀ᶠ i in l, RpowBound (e i).reference (e i).input p 2) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (logMomentFactor δ (1 + 2) *
        (Real.sqrt (2 * (1 + kernelFactor s (Fintype.card I)) /
          (1 - (2 * W) ^ 2 * kernelRatio s J C)) * H) ^ (1 - δ)) :=
  log_change_of_windows e (u := fun _ => u) (w := fun _ => w) hest
    (Eventually.of_forall fun _ => hu) (Eventually.of_forall fun _ => hv)
    hsp hr hw hH (Eventually.of_forall fun _ => hd) hδ hδ' hp b hi

/-- If either endpoint is the actual input, the same window supplies
all three required moments. -/
theorem log_change_of_matched_window (b : ∀ i, OrthonormalBasis (κ i) ℝ (F i))
    (hi : ∀ᶠ i in l, (e i).input = (e i).first ∨ (e i).input = (e i).last) :
    LimL2Bound l (fun i => (e i).inputLaw)
      (fun i y => Real.log (density (e i).p (e i).T y) -
        Real.log (density (e i).p (e i).S y))
      (logMomentFactor δ (1 + 2) *
        (Real.sqrt (2 * (1 + kernelFactor s (Fintype.card I)) /
          (1 - (2 * W) ^ 2 * kernelRatio s J C)) * H) ^ (1 - δ)) := by
  apply log_change_of_window e hest hu hv hsp hr hw hH hd hδ hδ' hp b
  have hp' : 1 ≤ p := le_trans ((le_div_iff₀ hδ).mpr (by linarith)) hp
  filter_upwards [endpoint_moments_of_window e hest hu hv hsp hr hp', hi] with i hm he
  rcases he with he | he
  · rw [he]
    exact hm.1.2.1
  · rw [he]
    exact hm.2.2.1

end Fixed

end UniqueCFT.Observation.Mixture.LocalExperiment
end
