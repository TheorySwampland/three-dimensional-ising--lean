module

public import StressTensor.IsingIII.TTT.Ward.Far
public import StressTensor.IsingIII.TTT.Ward.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Passing the outer stress to infinity over one fixed compact set.
Continuous dependence on the inverse distance is needed only near zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Matrix Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open scoped Topology

variable {K : Kernel}

/-- Multilinearity makes the rescaled profile vanish wherever the
stress window does, including at degenerate chart positions. -/
theorem far_zero (K : Kernel) (t : ℝ) (u : Point 2) (B : Tensor) : far K t u 0 B = 0 := by
  unfold far angular pair reduced
  rw [show transform (inversionMatrix u) 0 = 0 by simp [transform]]
  apply div_eq_zero_iff.mpr
  left
  apply mul_eq_zero_of_right
  apply MultilinearMap.map_coord_zero _ (0 : Fin 3)
  simp [transform]

private theorem far_near (h : IsAdmissible K) {u : Point 2} (hu : u ≠ 0)
    {H : Point 2 → Tensor} (hH : Continuous H) (B : Tensor) :
    ∀ᶠ p : ℝ × Point 2 in 𝓝 (0, u),
      ContinuousAt (fun z : ℝ × Point 2 => far K z.1 z.2 (H z.2) B) p := by
  have hd : Continuous (fun z : ℝ × Point 2 => z.1 • z.2 - pole) :=
    (continuous_fst.smul continuous_snd).sub continuous_const
  have hn (p : ℝ × Point 2) (hp : p.2 ≠ 0) :
      ContinuousAt (fun z : ℝ × Point 2 => z.1 • pole - Kelvin.inv z.2) p :=
    (continuous_fst.smul continuous_const).continuousAt.sub
      ((kelvin_cont hp).comp continuous_snd.continuousAt)
  filter_upwards [continuous_snd.continuousAt.eventually_ne hu,
    hd.continuousAt.eventually_ne (x := ((0 : ℝ), u)) (y := 0)
      (by simpa using pole_ne),
    (hn (0, u) hu).eventually_ne (y := 0) (by simpa using inv_ne hu)] with p hp hp' hp''
  have hc := angular_cont h (hn p hp) hp''
    (reflected_cont continuous_snd.continuousAt hp (hH.comp continuous_snd).continuousAt)
    (continuousAt_const (y := B)) B
  apply hc.div
  · exact continuousAt_const.mul (((radius_cont.comp hd).continuousAt.mul
      (radius_cont.comp continuous_snd).continuousAt).pow 3)
  · exact mul_ne_zero (by positivity) (pow_ne_zero _ (mul_ne_zero
      (radius_pos_of_ne _ hp').ne' (radius_pos_of_ne _ hp).ne'))

private theorem integrable_far_near (h : IsAdmissible K) {S : Set (Point 2)}
    (hc : IsCompact S) (hn : ∀ u ∈ S, u ≠ 0) {H : Point 2 → Tensor}
    (hH : Continuous H) (hs : ∀ u ∉ S, H u = 0)
    (B : Tensor) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Integrable (fun u => far K t u (H u) B) volume := by
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ S,
      ContinuousAt (fun z : ℝ × Point 2 => far K z.1 z.2 (H z.2) B) (t, u) :=
    hc.eventually_forall_of_forall_eventually fun u hu => far_near h (hn u hu) hH B
  filter_upwards [hp] with t ht
  have hsub : Function.support (fun u => far K t u (H u) B) ⊆ S :=
    fun u hu => by_contra fun h' => hu (by simp only [hs u h', far_zero])
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  refine ContinuousOn.integrableOn_compact hc fun u hu => ?_
  exact ((ht u hu).comp (f := fun v => (t, v))
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

theorem integrable_far_zero (h : IsAdmissible K) {S : Set (Point 2)}
    (hc : IsCompact S) (hn : ∀ u ∈ S, u ≠ 0) {H : Point 2 → Tensor}
    (hH : Continuous H) (hs : ∀ u ∉ S, H u = 0) (B : Tensor) :
    Integrable (fun u => far K 0 u (H u) B) volume :=
  (integrable_far_near h hc hn hH hs B).self_of_nhds

/-- The inverse-distance limit commutes with integration because the
same compact set supports every profile, and stays away from zero. -/
theorem integral_far (h : IsAdmissible K) {S : Set (Point 2)}
    (hc : IsCompact S) (hn : ∀ u ∈ S, u ≠ 0) {H : Point 2 → Tensor}
    (hH : Continuous H) (hs : ∀ u ∉ S, H u = 0) (B : Tensor) :
    Tendsto (fun t : ℝ => ∫ u, far K t u (H u) B) (𝓝[>] 0)
      (𝓝 (∫ u, far K 0 u (H u) B)) := by
  let F (t : ℝ) (u : Point 2) := far K t u (H u) B
  have h₀ (u : Point 2) (hu : u ∈ S) :
      ContinuousAt (fun p : ℝ × Point 2 => F p.1 p.2) (0, u) :=
    (far_near h (hn u hu) hH B).self_of_nhds
  have hF : ContinuousOn (F 0) S := fun u hu =>
    ((h₀ u hu).comp (f := fun v => (0, v))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hF
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ S, ‖F t u‖ ≤ C + 1 := by
    refine hc.eventually_forall_of_forall_eventually fun u hu => ?_
    exact (h₀ u hu).norm.eventually_le_const (lt_add_of_le_of_pos (hC u hu) zero_lt_one)
  let bound := S.indicator (fun _ => C + 1)
  have hi : Integrable bound volume :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  refine continuousAt_of_dominated (F := F)
    ((integrable_far_near h hc hn hH hs B).mono fun _ ht => ht.aestronglyMeasurable)
    ?_ hi (Eventually.of_forall fun u => ?_)
  · filter_upwards [hb] with t ht
    refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ S
    · rw [show bound u = C + 1 from Set.indicator_of_mem hu _]
      exact ht u hu
    simp [F, hs u hu, far_zero, bound, hu]
  · by_cases hu : u ∈ S
    · exact (h₀ u hu).comp (f := fun t => (t, u)) (continuous_id.prodMk continuous_const).continuousAt
    simp only [F, hs u hu, far_zero, continuousAt_const]

end StressTensor.IsingIII.TTT.Ward
end
