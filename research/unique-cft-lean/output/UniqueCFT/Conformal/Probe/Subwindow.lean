module

public import UniqueCFT.Conformal.Probe.Trim
public import UniqueCFT.Observation.Collision.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All uses of localized exponential bounds on the target chart.
An estimate on arbitrary small subregions covers the full region,
the collision tubes, and all boxes in a finite dyadic decomposition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Observation.Collision Set Metric Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {B Ω : Type*} [MeasurableSpace B] [MeasurableSpace Ω]
    {μ : Measure X} {ρ : Measure B} {p : B → Ω → ℝ} {ξ : Ω → X → ℝ}
    {c K L r : ℝ} {s : Regime} {g : Geometry} {N : ℕ}

/-- Bounds on arbitrary subsets with prescribed diameter are needed
only above a positive scale r, chosen before the mesh tends to zero. -/
structure Subwindow (ρ : Measure B) (p : B → Ω → ℝ) (ξ : Ω → X → ℝ)
    (μ : Measure X) (s : Regime) (c K L r : ℝ) : Prop where
  diameter : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * s.l
  window : ∀ u, r ≤ u → u ≤ s.l → ∀ S : Set X,
    (∀ᵐ x ∂μ.restrict S, ∀ᵐ y ∂μ.restrict S, ‖y - x‖ ≤ L * u) →
    Window ρ p ξ s.γ c K (μ.restrict S) u

namespace Subwindow

omit [BorelSpace X] in
theorem full (h : Subwindow ρ p ξ μ s c K L r) (hr : r ≤ s.l) :
    Window ρ p ξ s.γ c K μ s.l := by
  have h' := h.window s.l hr le_rfl Set.univ
  rw [Measure.restrict_univ] at h'
  exact h' h.diameter

theorem ball (h : Subwindow ρ p ξ μ s c K L r) (hL : 4 ≤ L) (hr : 0 < r)
    (hr' : r ≤ s.l) (z : X) :
    Window ρ p ξ s.γ c K (μ.restrict (Metric.ball z (2*r))) r := by
  apply h.window r le_rfl hr'
  have hb := ae_restrict_mem (μ := μ) (isOpen_ball (x := z) (ε := 2*r)).measurableSet
  filter_upwards [hb] with x hx
  filter_upwards [hb] with y hy
  rw [← dist_eq_norm]
  exact (dist_triangle_right y x z).trans (by
    nlinarith [mem_ball.mp hy, mem_ball.mp hx])

theorem dyadic [SecondCountableTopology X]
    (h : Subwindow ρ p ξ μ g.s c K L (g.s.width N)) (hL : 2 * g.enlargement ≤ L) :
    g.Windows ρ p ξ μ c K N := by
  have hle (i : ℕ) : g.s.width i ≤ g.s.l :=
    (g.s.width_antitone (Nat.zero_le i)).trans_eq g.s.width_zero
  apply g.windows_of_subsets
  · intro S _
    apply h.window _ (hle N) le_rfl
    exact ae_restrict_of_ae (h.diameter.mono fun _ hx => ae_restrict_of_ae hx)
  intro i z S hS hball
  apply h.window _ (g.s.width_antitone i.isLt.le) (hle i)
  have hb := (ae_restrict_mem (μ := μ) hS).mono fun _ hx => Metric.mem_closedBall.mp (hball hx)
  filter_upwards [hb] with x hx
  filter_upwards [hb] with y hy
  rw [← dist_eq_norm]
  apply (dist_triangle_right y x z).trans
  apply (add_le_add hy hx).trans
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hL (g.s.width_pos i).le

end Subwindow

variable {ι : Type*} {l : Filter ι}
  {Y Λ : ι → Type*} [∀ i, MeasurableSpace (Y i)] [∀ i, Fintype (Λ i)]
  [∀ i, MeasurableSpace (Λ i)] [∀ i, MeasurableSingletonClass (Λ i)]
  {σ : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (σ i)]
  {q : ∀ i, Y i → Λ i → ℝ} {η : ∀ i, Λ i → X → ℝ} {V : Set X}
  [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (ν : Measure X) [Measure.IsAddHaarMeasure ν] [IsFiniteMeasure μ]
  {A : ℝ}

include ν in
theorem tails_of_subwindow (hdim : Module.finrank ℝ X = 3)
    (hV : IsOpen V) (hμ : ∀ᵐ x ∂μ, x ∈ V) (hA : 0 ≤ A) (hm : ∀ᵐ x ∂μ, ‖x‖ ≤ A)
    (mp : ∀ i j, Measurable fun y => q i y j)
    (hpos : ∀ i y j, 0 ≤ q i y j) (hone : ∀ i y, ∑ j, q i y j = 1)
    (mξ : ∀ i j, Measurable (η i j))
    (hc : 0 < c) (hK : 1 ≤ K) (hL : 4 ≤ L)
    (hw : ∀ r : ℝ, 0 < r → r ≤ s.l →
      ∀ᶠ i in l, Subwindow (σ i) (q i) (η i) μ s c K L r)
    (n : ℕ)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ d : ENNReal, 0 < d ∧ ∀ S : Set X,
      MeasurableSet S → μ S ≤ d → ∀ᶠ i in l,
      (∫ z in univ ×ˢ {x | ∃ k, x k ∈ S}, kernel (q i) (η i) n z.1 z.2 ^ 2
        ∂(σ i).prod (locations μ n)) ≤ ε) :
    SmallTails l σ μ V (fun i => kernel (q i) (η i) n) := by
  refine smallTails_of_cuts hV hμ ?_ hb ?_
  · filter_upwards [hw s.l s.pos le_rfl] with i hi
    exact kernel_memLp (mp i) (hpos i) (hone i) (mξ i) (hi.full le_rfl) n
  intro ε hε
  have hl := (tendsto_collisionCost s.subcritical n A K c).eventually_le_const hε
  obtain ⟨d, hd, hδ⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨min (d / 2) s.l, lt_min (half_pos hd) s.pos, ?_⟩
  intro b h h'
  obtain ⟨hbd, hbr⟩ := le_min_iff.mp h'
  have hc' : collisionCost n A K c s.γ b ≤ ε :=
    hδ (mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos h]; linarith))
  filter_upwards [hw b h hbr] with i hi
  exact (collision_bound ν hdim (mp i) (hpos i) (hone i) (mξ i) hc hK s.small
    s.subcritical (hi.full hbr) h (hbr.trans s.small) hA hm (hi.ball hL h hbr) n).trans hc'

end UniqueCFT.Probe
end
