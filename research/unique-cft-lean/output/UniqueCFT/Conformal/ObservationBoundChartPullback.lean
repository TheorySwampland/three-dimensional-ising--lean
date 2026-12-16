module

public import UniqueCFT.Conformal.Probe.Pullback
public import UniqueCFT.Lattice.Even.WickLimit
import Mathlib.MeasureTheory.Integral.Pi

/-! Transport the uniform Wick envelope to all insertion positions in a
fixed observation chart. A bound on the one-point pushforward suffices,
with its kth power controlling the order-k tensor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

namespace Probe.Pullback

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {C : ℝ}

private theorem pi_le_smul [IsFiniteMeasure μ] {ν : Measure X} [IsFiniteMeasure ν]
    {c : ENNReal} (h : μ ≤ c • ν) (k : ℕ) :
    Measure.pi (fun _ : Fin k => μ) ≤ c ^ k • Measure.pi (fun _ : Fin k => ν) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul]
    exact le_of_eq (Measure.pi_eq fun S _ => by rw [Measure.pi_pi]; simp)
  | succ k ih =>
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm
    have hn := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm
    rw [← hm.map_eq, ← hn.map_eq, ← Measure.map_smul _ hn.aemeasurable]
    refine Measure.map_mono ?_ hm.measurable
    have hs := Measure.prod_mono h ih
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← pow_succ'] at hs
    exact hs

theorem tuple [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Probe.Pullback μ ν T C) (k : ℕ) :
    Probe.Pullback (Measure.pi (fun _ : Fin k => μ)) (Measure.pi (fun _ : Fin k => ν))
      (fun x => T ∘ x) (C ^ k) := by
  refine ⟨pow_nonneg h.nonneg _, Measurable.of_eval fun i =>
    h.measurable.comp (measurable_pi_apply i), ?_⟩
  rw [ENNReal.ofReal_pow h.nonneg]
  have he := Measure.pi_map_pi (μ := fun _ : Fin k => μ)
    (f := fun _ => T) (fun _ => h.measurable.aemeasurable)
  exact he.le.trans (pi_le_smul h.map_le _)

theorem quasi (h : Probe.Pullback μ ν T C) : QuasiMeasurePreserving T μ ν :=
  ⟨h.measurable.aemeasurable, fun s hs =>
    ((h.map_le s).trans_eq (by rw [smul_apply, hs, smul_zero])).antisymm bot_le⟩

end Probe.Pullback

namespace Sampling

/-- Mean square convergence including eventual integrability of the
squared errors. The latter is needed to add Bochner integrals. -/
structure SqApproximation {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    (A : ℕ → X → ℝ) (Y : X → ℝ) : Prop where
  tendsto : Tendsto (fun n => ∫ x, (A n x - Y x) ^ 2 ∂ρ) atTop (𝓝 0)
  integrable : ∀ᶠ n in atTop, Integrable (fun x => (A n x - Y x) ^ 2) ρ

namespace SqApproximation

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {A B : ℕ → X → ℝ} {Y Z g : X → ℝ}

theorem of_majorant (hA : ∀ n, AEStronglyMeasurable (A n) ρ) (hg : MemLp g 2 ρ)
    (hb : ∀ᵐ x ∂ρ, ∀ᶠ n in atTop, |A n x| ≤ g x)
    (hu : ∀ᶠ n in atTop, ∀ᵐ x ∂ρ, |A n x| ≤ g x)
    (ht : ∀ᵐ x ∂ρ, Tendsto (fun n => A n x) atTop (𝓝 (Y x))) :
    SqApproximation ρ A Y := by
  refine ⟨tendsto_sq_error_of_majorant hA hg hb hu ht, ?_⟩
  have hy : MemLp Y 2 ρ := by
    refine hg.mono (aestronglyMeasurable_of_tendsto_ae atTop hA ht) ?_
    filter_upwards [ht, hb] with x hx hx'
    exact (le_of_tendsto hx.abs hx').trans (le_abs_self _)
  filter_upwards [hu] with n hn
  have ha : MemLp (A n) 2 ρ := by
    refine hg.mono (hA n) ?_
    filter_upwards [hn] with x hx
    exact hx.trans (le_abs_self _)
  exact (ha.sub hy).integrable_sq

theorem compare (ha : SqApproximation ρ A Y) (hb : SqApproximation ρ B Z)
    (he : Y =ᵐ[ρ] Z) :
    Tendsto (fun n => ∫ x, (A n x - B n x) ^ 2 ∂ρ) atTop (𝓝 0) := by
  have hu := (ha.tendsto.add hb.tendsto).const_mul 2
  simp only [add_zero, mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [ha.integrable, hb.integrable] with n hn hm
  rw [← integral_add hn hm, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (Integrable.const_mul (hn.add hm) 2) ?_
  filter_upwards [he] with x hx
  rw [hx]
  nlinarith [sq_nonneg (A n x + B n x - 2 * Z x)]

end SqApproximation

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R C : ℝ}

/-- Pointwise convergence on configurations with distinct coordinate
projections. No value of the kernel on an excluded hyperplane is used. -/
def SampledMomentLimit (ν : CriticalState) (p : NormalizationTest) (K : CorrelationKernel)
    (P : ∀ n, Grid (mesh n)) : Prop :=
  ∀ (k : ℕ) (x : Config 2 k), (∀ i : Fin 3, Function.Injective (fun j => x j i)) →
    Tendsto (fun n => spinMomentDensity ν p (mesh n) ((P n).site ∘ x)) atTop (𝓝 (K k x))

variable {P : ∀ n, Grid (mesh n)} {ρ : Measure (Point 2)} [IsFiniteMeasure ρ]
    {T : Point 2 → Point 2}

/-- The same L² convergence holds in each fixed regular chart, with
a measurable observation weight that may jump at layer boundaries. -/
theorem SampledMomentLimit.pullback (ht : SampledMomentLimit ν p K P)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : 0 < R) (hT : Probe.Pullback ρ (localVolume R) T C)
    (w : Point 2 → ℝ) (hw : Measurable w) {B : ℝ} (hb : ∀ᵐ x ∂ρ, |w x| ≤ B) (k : ℕ) :
    SqApproximation (Measure.pi (fun _ : Fin k => ρ))
      (fun n x => (∏ i, w (x i)) * spinMomentDensity ν p (mesh n) ((P n).site ∘ T ∘ x))
      (fun x => (∏ i, w (x i)) * K k (T ∘ x)) := by
  obtain ⟨g, hg, hbound⟩ := spinMomentDensity_majorant hμ hK hR k
  let γ := Measure.pi (fun _ : Fin k => ρ)
  have hp := hT.tuple k
  have hw' : ∀ᵐ x : Config 2 k ∂γ, |∏ i, w (x i)| ≤ |B| ^ k := by
    have ha : ∀ᵐ x : Config 2 k ∂γ, ∀ i, |w (x i)| ≤ B :=
      ae_all_iff.mpr fun i =>
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => ρ) (i := i)).eventually hb
    filter_upwards [ha] with x hx
    rw [Finset.abs_prod, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (hx i).trans (le_abs_self _))
  have hpos := hp.quasi.ae (ae_configuration R k)
  have hh (n : ℕ) (hn : ∀ (Q : Grid (mesh n)) (y : Config 2 k),
      Function.Injective y → (∀ i, ‖y i‖ ≤ R) →
        |spinMomentDensity ν p (mesh n) (Q.site ∘ y)| ≤ g y)
      (x : Config 2 k) (hx : |∏ i, w (x i)| ≤ |B| ^ k)
      (hy : Function.Injective (T ∘ x) ∧ ∀ i, ‖(T ∘ x) i‖ ≤ R) :
      |(∏ i, w (x i)) * spinMomentDensity ν p (mesh n) ((P n).site ∘ T ∘ x)| ≤
        |B| ^ k * |g (T ∘ x)| := by
    rw [abs_mul]
    exact mul_le_mul hx ((hn _ _ hy.1 hy.2).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
  have hm : Measurable (fun x : Config 2 k => ∏ i, w (x i)) :=
    Finset.measurable_prod _ fun i _ => hw.comp (measurable_pi_apply i)
  refine SqApproximation.of_majorant
    (A := fun n x => (∏ i, w (x i)) * spinMomentDensity ν p (mesh n) ((P n).site ∘ T ∘ x))
    (Y := fun x => (∏ i, w (x i)) * K k (T ∘ x))
    (fun n => (hm.mul ((measurable_spinMomentDensity ν p (P n) k).comp
      hp.measurable)).aestronglyMeasurable) ((hp.square hg).1.abs.const_mul (|B| ^ k)) ?_ ?_ ?_
  · filter_upwards [hw', hpos] with x hx hy
    exact hbound.mono fun n hn => hh n hn x hx hy
  · filter_upwards [hbound] with n hn
    filter_upwards [hw', hpos] with x hx hy
    exact hh n hn x hx hy
  · filter_upwards [hp.quasi.ae (ae_distinct_coordinates R k)] with x hx
    exact (ht k (T ∘ x) hx).const_mul _

end Sampling
end UniqueCFT
end
