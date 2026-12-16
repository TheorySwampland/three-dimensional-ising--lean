module

public import UniqueCFT.Entropy.Inner.Saturation.Clip
public import UniqueCFT.Lattice.ContactTransfer.Uniform
public import UniqueCFT.Lattice.Strip.Entropy
public import UniqueCFT.Selection.Kernel.Radius

/-! Transfer of a countable family of probes for the critical plane.
The test measure may be the two-sided logarithmic time probability.
There is no control assumption on unmasked straight sweep rates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter Real Selection ContactTransfer
open QFTModel.Ising3D (CriticalState)
open scoped ENNReal Topology

variable {ι : Type*} {P : ι → Set ℂ} {N ε : ℕ → ℝ} {m : ℕ → ℝ → ℂ → ℝ}
    {ν : CriticalState} {α a b : ℝ} {ρ : Measure ℝ} {T : ℝ → ℝ≥0∞}

theorem plane_endpoint_bound (ν : CriticalState) (hP : ∀ i, Window (P i))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : Tendsto N atTop atTop) :
    EndpointBound (planeEntropy ν) N a b P := by
  intro i r hr hi
  obtain ⟨C,hC⟩ := probeInfo_uniform ν (hP i) hi (mul_nonneg hb hr.le) hN
  refine ⟨C,?_⟩
  filter_upwards [hC,hN.eventually (eventually_gt_atTop 0)] with j hj hn
  exact hj _ (mul_nonneg ha (mul_nonneg hn.le hr.le))

theorem Detects.transfer [Countable ι] [IsFiniteMeasure ρ]
    (h : Detects ρ (planeEntropy ν) N a b P T)
    (hρ : ρ ≪ volume) (hr : ∀ᵐ r ∂ρ, 0 < r) (ht : AEMeasurable T ρ)
    (hP : ∀ i, Window (P i)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN : Tendsto N atTop atTop) (hpos : ∀ j, 0 < N j)
    (hm : ∀ j, Mask (m j) (ε j)) (hε : ∀ j, 0 ≤ ε j) (he : Tendsto ε atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun j => ∫ r, max (clip M (T r) - maskedContact (planeEntropy ν) N m a b j r) 0
      ∂ρ) atTop (𝓝 0) :=
  (h.interior M).transfer hρ hr (integrable_clip ht hM)
    (planeEntropy_submodular ν) (planeEntropy_empty ν) (planeEntropy_siteBound ν)
    hP ha hb hN hpos hm hε he (plane_endpoint_bound ν hP ha hb hN)

theorem Detects.restrict_positive
    (h : Detects (volume.restrict (Ioi 0)) (planeEntropy ν) N a b P T)
    (hρ : ρ ≪ volume.restrict (Ioi 0)) : Detects ρ (planeEntropy ν) N a b P T :=
  hρ.ae_le h

/-- The compact interval version of the positive-part lower bound. -/
theorem Detects.interval [Countable ι]
    (h : Detects (volume.restrict (Ioi 0)) (planeEntropy ν) N a b P T)
    (ht : AEMeasurable T (volume.restrict (Ioi 0))) (hP : ∀ i, Window (P i))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : Tendsto N atTop atTop) (hpos : ∀ j, 0 < N j)
    (hm : ∀ j, Mask (m j) (ε j)) (hε : ∀ j, 0 ≤ ε j) (he : Tendsto ε atTop (𝓝 0))
    {M l : ℝ} (hM : 0 ≤ M) (hl : 0 < l) (R : ℝ) :
    Tendsto (fun j => ∫ r in Icc l R,
      max (clip M (T r) - maskedContact (planeEntropy ν) N m a b j r) 0)
      atTop (𝓝 0) := by
  have hac : volume.restrict (Icc l R) ≪ volume.restrict (Ioi 0) :=
    (Measure.restrict_mono (show Icc l R ⊆ Ioi 0 from fun _ hr => hl.trans_le hr.1) le_rfl).absolutelyContinuous
  exact (h.restrict_positive hac).transfer Measure.restrict_le_self.absolutelyContinuous
    (hac.ae_le (ae_restrict_mem measurableSet_Ioi)) (ht.mono_ac hac) hP ha hb hN hpos hm hε he hM

/-- Use the full logarithmic kernel in a single step. The errors are
integrated on their individual physical intervals before extraction. -/
theorem Detects.time [Countable ι]
    (h : Detects (volume.restrict (Ioi 0)) (planeEntropy ν) N a b P T)
    (ht : AEMeasurable T (volume.restrict (Ioi 0))) (hP : ∀ i, Window (P i))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : Tendsto N atTop atTop) (hpos : ∀ j, 0 < N j)
    (hm : ∀ j, Mask (m j) (ε j)) (hε : ∀ j, 0 ≤ ε j) (he : Tendsto ε atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) (hα : 0 < α) :
    Tendsto (fun j => ∫ s,
      max (clip M (T (exp s)) - maskedContact (planeEntropy ν) N m a b j (exp s)) 0
        ∂timeMeasure α) atTop (𝓝 0) := by
  let := timeMeasure.probability hα
  have hac := (timeMeasure.exp_quasiMeasurePreserving α).absolutelyContinuous
  have ht' := ht.mono_ac hac
  have hi := (h.restrict_positive hac).transfer
    (hac.trans Measure.restrict_le_self.absolutelyContinuous)
    (hac.ae_le (ae_restrict_mem measurableSet_Ioi)) ht' hP ha hb hN hpos hm hε he hM
  refine hi.congr fun j => ?_
  exact integral_map continuous_exp.measurable.aemeasurable
    ((((integrable_clip ht' hM).aemeasurable.sub
      (measurable_maskedContact (planeEntropy ν) N a b (hm j)).aemeasurable).max
        aemeasurable_const).aestronglyMeasurable)

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
