module

public import StressTensor.Agreement.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exterior truncation centered on the actual lattice site. It allows
magnetic legs to collide with each other. The moving cell boundaries
converge to the fixed exterior condition outside finitely many spheres. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    {a : ℝ}

def outside (ρ : ℝ) : Set (Position m) := {p | ∀ i, ρ ≤ ‖p.2 i - p.1‖}

def cut (ρ a : ℝ) : Set (Position m) := {p | locate a (select a p) ∈ outside ρ}

def cutStep (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (H : Point 2 → Tensor) (f : Fin m → RealTest) (ρ a : ℝ) : Position m → ℝ :=
  (cut ρ a).indicator (step ν z ℓ H f a)

theorem measurable_outside (ρ : ℝ) : MeasurableSet (outside (m := m) ρ) := by
  rw [outside, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (show Measurable (fun p : Position m => ‖p.2 i - p.1‖) by fun_prop)

theorem measurable_cut (ha : 0 < a) (ρ : ℝ) : MeasurableSet (cut (m := m) ρ a) := by
  have hm : Measurable (select (m := m) a) := measurable_to_countable (fun y => fiber_measurable ha (select a y))
  exact ((measurable_of_countable (locate a)).comp hm) (measurable_outside ρ)

theorem integrable_cutStep (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (hH : IsTensorTest H) (hf : IsCompactFamily f) (ρ : ℝ) :
    Integrable (cutStep ν z ℓ H f ρ a) volume :=
  (integral_step ν z ℓ ha hH hf).1.indicator (measurable_cut ha ρ)

/-- The finitely many cutoff spheres have zero product volume, including
for the sup norm used by the lattice boxes. -/
theorem ae_away_spheres (m : ℕ) (ρ : ℝ) :
    ∀ᵐ p : Position m ∂volume, ∀ i, ‖p.2 i - p.1‖ ≠ ρ := by
  rw [ae_all_iff]
  intro i
  have hm : MeasurableSet {p : Position m | ‖p.2 i - p.1‖ ≠ ρ} :=
    (isOpen_ne_fun (show Continuous (fun p : Position m => ‖p.2 i - p.1‖) by fun_prop)
      continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
  apply (Measure.ae_ae_comm (p := fun (x : Point 2) (y : Config 2 m) => ‖y i - x‖ ≠ ρ) hm).mpr
  refine Eventually.of_forall fun y => ?_
  rw [ae_iff]
  convert Measure.addHaar_sphere (volume : Measure (Point 2)) (y i) ρ using 2
  ext x
  simp only [Set.mem_ofPred_eq, ne_eq, not_not, Metric.mem_sphere, dist_eq_norm, norm_sub_rev x]

theorem cut_stabilizes (ρ : ℝ) (p : Position m) (hp : ∀ i, ‖p.2 i - p.1‖ ≠ ρ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), p ∈ cut ρ a ↔ p ∈ outside ρ := by
  have he (i : Fin m) : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ρ ≤ ‖(locate a (select a p)).2 i - (locate a (select a p)).1‖ ↔ ρ ≤ ‖p.2 i - p.1‖ := by
    have ht := (((tendsto_pi_nhds.mp (locate_tendsto p).snd_nhds i).sub
      (locate_tendsto p).fst_nhds).norm)
    rcases lt_or_gt_of_ne (hp i) with h | h
    · exact (ht.eventually_lt_const h).mono fun _ h' => iff_of_false (not_le.mpr h') (not_le.mpr h)
    exact (ht.eventually_const_lt h).mono fun _ h' => iff_of_true h'.le h.le
  exact (eventually_all.mpr he).mono fun _ h => forall_congr' h

theorem cutStep_tendsto_ae (hK : HasSeparatedLimit ν z ℓ K) (hH : IsTensorTest H)
    (f : Fin m → RealTest) (ρ : ℝ) :
    ∀ᵐ p ∂volume, Tendsto (fun a => cutStep ν z ℓ H f ρ a p) (𝓝[>] 0)
      (𝓝 ((outside ρ).indicator (integrand K H f) p)) := by
  filter_upwards [step_tendsto_ae hK hH f, ae_away_spheres m ρ] with p ht hp
  by_cases h : p ∈ outside ρ
  · rw [Set.indicator_of_mem h]
    exact ht.congr' ((cut_stabilizes ρ p hp).mono fun _ he =>
      (Set.indicator_of_mem (he.mpr h) _).symm)
  rw [Set.indicator_of_notMem h]
  exact tendsto_const_nhds.congr' ((cut_stabilizes ρ p hp).mono fun _ he =>
    (Set.indicator_of_notMem (mt he.mp h) _).symm)

end StressTensor.Agreement
end
