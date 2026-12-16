module

public import UniqueCFT.Conformal.Probe.Quiet
public import UniqueCFT.Conformal.Probe.Reports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A family of true finite reports at two potentially different
resolutions. The estimates do not require any ratio between them. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory QFTInfra.Foundation Filter Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision Overlap Lattice.Collision

universe u
variable {ι : Type*} {l : Filter ι} {D I : ι → Finset Site}
  {B : ι → Type u} [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  {R T : ι → ℝ} {a : ∀ i, ↥(D i) → B i} {b : ∀ i, ↥(I i) → B i}
  {C P L w A : ℝ} {ν : CriticalState} {V : Set (Point 2)}

/-- The exterior directions are measured in common spatial units.
Cells intersecting the boundary may be visible to the exterior. -/
structure GridFamily (l : Filter ι) (ν : CriticalState) (C L w : ℝ) (V : Set (Point 2))
    (R T : ι → ℝ) (a : ∀ i, ↥(D i) → B i) (b : ∀ i, ↥(I i) → B i) : Prop where
  model : Tendsto R l atTop
  input : Tendsto T l atTop
  experiments : ∀ᶠ i in l, Experiment ν C L w (R i) (T i) (a i) (b i) (volume.restrict V)
  range : ∀ τ : ℝ, 0 < τ → τ ≤ w → ∀ᶠ i in l, ∀ u : ℝ, τ ≤ u → u ≤ 1 →
    InteractionRange (a i) (b i) (u * R i) (L * (u * T i))
  quiet : ∀ τ : ℝ, 0 < τ → ∀ᶠ i in l, Quiet V τ (R i) (a i)

theorem atTop_mesh (h : Tendsto R l atTop) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∀ᶠ i in l, c ≤ r * R i :=
  (h.eventually (eventually_ge_atTop (c / r))).mono fun _ hi => (div_le_iff₀' hr).mp hi

namespace GridFamily

variable (h : GridFamily l ν C L w V R T a b)
  (p : Parameter.{u} ν P C L) (hw : 0 < w) (hδ : w ≤ p.δ)

include h

theorem representatives (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ w) :
    ∀ᶠ i in l, ∃ s : Point 2 → ↥(D i),
      Reports ν C p.W τ (R i) (T i) (volume.restrict V) (a i) (b i) s ∧
      ∀ σ, gridSignal ν (R i) s σ =ᵐ[volume.restrict V] field ν (D i) (R i) σ := by
  filter_upwards [h.experiments, h.range τ hτ hτ', atTop_mesh h.model hτ 1,
    atTop_mesh h.input hτ 1] with i hi hr hR hT
  obtain ⟨s, ms, hs, he⟩ := hi.finite_sampler (pos_of_mul_pos_right (zero_lt_one.trans_le hR) hτ.le)
  refine ⟨s, ⟨hR, hT, hi.model, hi.input, hi.modelDose, hi.inputDose, ?_, ms, hs⟩, he⟩
  intro u hu hu' x y hxy k j hk hj
  have ht := pos_of_mul_pos_right (zero_lt_one.trans_le hT) hτ.le
  exact (hr u hu hu' x y hxy k j hk hj).trans
    (mul_le_mul_of_nonneg_right p.width (mul_nonneg (hτ.le.trans hu) ht.le))

variable [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
    [IsFiniteMeasure (volume.restrict V)]

include hw hδ

theorem windows : ∀ᶠ i in l, Window (inputLaw (b i)) (exteriorPrior (a i))
    (field ν (D i) (R i)) p.γ p.c p.K (volume.restrict V) w := by
  filter_upwards [h.experiments, atTop_mesh h.model hw 1, atTop_mesh h.input hw 1]
    with i hi hR hT
  exact hi.full_window p hw hδ hR hT

theorem tails [l.NeBot] (hC : 0 < C) (hA : 0 ≤ A)
    (hm : volume.restrict V ≤ Sampling.localVolume A) (hu : IsOpen V) (n : ℕ) :
    SmallTails l (fun i => inputLaw (b i)) (volume.restrict V) V
      (fun i => kernel (exteriorPrior (a i)) (field ν (D i) (R i)) n) := by
  obtain ⟨i, hi⟩ := h.experiments.exists
  have hdiam : ∀ᵐ x ∂volume.restrict V, ∀ᵐ y ∂volume.restrict V, ‖y - x‖ ≤ p.W * w :=
    hi.diameter.mono fun _ hx => hx.mono fun _ hy =>
      hy.trans (mul_le_mul_of_nonneg_right p.width hw.le)
  have hW : 4 ≤ p.W := by nlinarith [p.ratios.sep_large, p.diameter]
  exact report_tails_of_representatives p.windows hw (hδ.trans p.small_le) hδ hm hdiam
    (h.representatives p) p.upper p.dose_pos p.moment hC hW hA hu (ae_restrict_mem hu.measurableSet) n

end GridFamily
end UniqueCFT.Probe
end
