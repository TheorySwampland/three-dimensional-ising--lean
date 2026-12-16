module

public import UniqueCFT.Lattice.Overlap.Auxiliary
public import UniqueCFT.Observation.Collision.Box

/-! The local overlap windows used in the collision decomposition. Once
the dyadic cutoff is fixed, only the smallest radius needs a mesh check.
The moment constants are independent of the cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

universe uB

variable {ν : CriticalState} {C L c K δ R T : ℝ}
    {B : Type uB} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B}
    {μ : Measure (Point 2)} [IsFiniteMeasure μ] {r : Point 2 → ↥D}
    {g : Collision.Geometry} {N : ℕ}

/-- All enlarged boxes, including the holes removed around conditioned
labels, receive the same auxiliary likelihood bound. -/
theorem GridWindows.dyadic (h : GridWindows.{uB} ν g.s.γ C L c K δ)
    (hL : 2 * g.enlargement ≤ L) (hsmall : g.s.l ≤ δ)
    (hR : 1 ≤ g.s.width N * R) (hT : 1 ≤ g.s.width N * T)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a)
    (hv' : ∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R)
    (ha' : ∀ k, ‖a k‖ ^ 2 ≤ C / varianceScale ν T)
    (hvis : ∀ u : ℝ, 0 < u → u ≤ g.s.l → 1 ≤ u * R → 1 ≤ u * T →
      InteractionRange v a (u * R) (L * (u * T)))
    (hm : μ ≤ volume) (mr : Measurable r)
    (hr : ∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹)
    (hdiam : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * g.s.l) :
    g.Windows (inputLaw a) (exteriorPrior v) (gridSignal ν R r) μ c K N := by
  have hR' := pos_of_mul_pos_right (zero_lt_one.trans_le hR) (g.s.width_pos N).le
  have hT' := pos_of_mul_pos_right (zero_lt_one.trans_le hT) (g.s.width_pos N).le
  have hw (u : ℝ) (hlo : g.s.width N ≤ u) (hhi : u ≤ g.s.l) (S : Set (Point 2))
      (hS : ∀ᵐ x ∂μ.restrict S, ∀ᵐ y ∂μ.restrict S, ‖y - x‖ ≤ L * u) :
      Collision.Window (inputLaw a) (exteriorPrior v) (gridSignal ν R r) g.s.γ c K
        (μ.restrict S) u := by
    have hu := (g.s.width_pos N).trans_le hlo
    have hs := hR.trans (mul_le_mul_of_nonneg_right hlo hR'.le)
    have ht := hT.trans (mul_le_mul_of_nonneg_right hlo hT'.le)
    exact h hu (hhi.trans hsmall) hs ht hv ha hv' ha' (hvis u hu hhi hs ht)
      (Measure.restrict_le_self.trans hm) mr (ae_restrict_of_ae hr) hS
  have hle (i : ℕ) : g.s.width i ≤ g.s.l :=
    (g.s.width_antitone (Nat.zero_le i)).trans_eq g.s.width_zero
  apply g.windows_of_subsets
  · intro S _
    apply hw _ (hle N) le_rfl
    exact ae_restrict_of_ae (hdiam.mono fun _ hx => ae_restrict_of_ae hx)
  intro i z S hS hball
  apply hw _ (g.s.width_antitone i.isLt.le) (hle i)
  have hb := (ae_restrict_mem (μ := μ) hS).mono fun _ hx => Metric.mem_closedBall.mp (hball hx)
  filter_upwards [hb] with x hx
  filter_upwards [hb] with y hy
  rw [← dist_eq_norm]
  apply (dist_triangle_right y x z).trans
  apply (add_le_add hy hx).trans
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL (g.s.width_pos i).le

end UniqueCFT.Overlap
end
