module

public import UniqueCFT.Conformal.Probe.Collision
public import UniqueCFT.Lattice.Overlap.Auxiliary
import Mathlib.Tactic.Linarith

/-! Collision tail for the actual finite-grid observation experiment.
The two samplers can have different microscopic radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

universe uB

variable {ν : CriticalState} {C L c K δ R T γ l r A : ℝ}
    {B : Type uB} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B}
    {μ : Measure (Point 2)} [IsFiniteMeasure μ] {sampler : Point 2 → ↥D}

/-- On any sufficiently small spatial window and with any admissible
exterior reports, all configurations containing a pair within r have
uniformly small squared mass. -/
theorem GridWindows.collision (h : GridWindows.{uB} ν γ C L c K δ)
    (hγ : γ < 3 / 4) (hc : 0 < c) (hK : 1 ≤ K) (hL : 4 ≤ L)
    (hr : 0 < r) (hrl : r ≤ l) (hl : l ≤ δ) (hl' : l ≤ 1)
    (hR : 1 ≤ r * R) (hT : 1 ≤ r * T)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a)
    (hv' : ∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R)
    (ha' : ∀ k, ‖a k‖ ^ 2 ≤ C / varianceScale ν T)
    (hvis : ∀ u : ℝ, r ≤ u → u ≤ l →
      InteractionRange v a (u * R) (L * (u * T)))
    (hm : μ ≤ volume) (mr : Measurable sampler)
    (hs : ∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (sampler x).val - x‖ ≤ R⁻¹)
    (hA : 0 ≤ A) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ A)
    (hdiam : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * l) (n : ℕ) :
    (∫ z in Set.univ ×ˢ {x : Fin n → Point 2 | ¬Collision.Separated r x},
      Probe.kernel (exteriorPrior v) (gridSignal ν R sampler) n z.1 z.2 ^ 2
        ∂(inputLaw a).prod (Collision.locations μ n)) ≤ Probe.collisionCost n A K c γ r := by
  have hR' := pos_of_mul_pos_right (zero_lt_one.trans_le hR) hr.le
  have hT' := pos_of_mul_pos_right (zero_lt_one.trans_le hT) hr.le
  have hsR := hR.trans (mul_le_mul_of_nonneg_right hrl hR'.le)
  have hsT := hT.trans (mul_le_mul_of_nonneg_right hrl hT'.le)
  have hl₀ := hr.trans_le hrl
  have hfull := h hl₀ hl hsR hsT hv ha hv' ha'
    (hvis l hrl le_rfl) hm mr hs hdiam
  have hdim : Module.finrank ℝ (Point 2) = 3 := by
    change Module.finrank ℝ (Fin 3 → ℝ) = 3
    simp
  refine Probe.collision_bound volume hdim (measurable_exteriorPrior v)
    (exteriorPrior_nonneg v) (exteriorPrior_sum v) (measurable_gridSignal ν R mr)
    hc hK hl' hγ hfull hr (hrl.trans hl') hA hμ ?_ n
  intro z
  refine h hr (hrl.trans hl) hR hT hv ha hv' ha' (hvis r le_rfl hrl)
    (Measure.restrict_le_self.trans hm) mr (ae_restrict_of_ae hs) ?_
  have hb := ae_restrict_mem (μ := μ) (isOpen_ball (x := z) (ε := 2*r)).measurableSet
  filter_upwards [hb] with x hx
  filter_upwards [hb] with y hy
  rw [← dist_eq_norm]
  exact (dist_triangle_right y x z).trans (by
    nlinarith [mem_ball.mp hy, mem_ball.mp hx])

end UniqueCFT.Overlap
end
