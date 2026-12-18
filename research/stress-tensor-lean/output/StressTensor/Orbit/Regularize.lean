module

public import StressTensor.Orbit.Displacement
public import StressTensor.Orbit.Jensen
public import StressTensor.Route.Polynomial.Regular.Displacement

/-! The lattice orbit reading admits an arbitrarily accurate smooth
approximation, uniformly in the tail of the mesh sequence. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Separation
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ η : FieldLaw} {K : CorrelationKernel}
    {z : ℝ → NormalizationFactor} {A : WightmanFamily 2} {Δ : ℝ}
    {R B δ : ℝ} {f : Point 2 → ℝ}
    {g h : Fin 4} {u v w y : ℕ → Shift}

theorem measurable_placed (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (g h : Fin 4) (R : ℝ) (hf : Measurable f) (u : Shift) :
    Measurable (placed ν p P g h R f u) :=
  measurable_sample ν p a (measurable_pairSites P g h u) hf

theorem abs_regular_le (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4) (R : ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (σ : SpinConfiguration) :
    |regular ν p P r t ht g h R f σ| ≤
      ∫ _x : Point 2, B * (1 / |normalization ν p a|) ^ 2 ∂localVolume R := by
  let C := ∫ _x : Point 2, B * (1 / |normalization ν p a|) ^ 2 ∂localVolume R
  rw [regular_eq_integral_placed _ _ _ _ _ _ _ _ _ _ hf hb,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((seedWeight_integrable r).mul_const C)
    (Eventually.of_forall fun e => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (seedWeight_nonneg r e)]
    exact mul_le_mul_of_nonneg_left (abs_placed_le _ _ _ _ _ _ _ hb _ _) (seedWeight_nonneg _ _)
  rw [integral_mul_const,seedWeight_mass,one_mul]

set_option maxHeartbeats 600000 in
theorem regular_cost (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (r : Seed) (t : ℝ) (ht : 0 < t) (g h : Fin 4) (R : ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) {ε : ℝ}
    (he : ∀ᵐ e ∂configurationVolume 1 2, cost ν p P g h R f (t • e) ≤ ε) :
    (∫ σ, (regular ν p P r t ht g h R f σ - placed ν p P g h R f 0 σ)^2
      ∂ν.val.toMeasure) ≤ ε := by
  let X := placed ν p P g h R f
  have hv : Measurable (fun z : Shift × SpinConfiguration => t • z.1) :=
    (show Continuous (fun x : Shift => t • x) from continuous_const_smul t).measurable.comp measurable_fst
  have hm : Measurable (fun z : Shift × SpinConfiguration => X (t • z.1) z.2) :=
    (measurable_placed_shift ν p P g h R f hf).comp
      (hv.prodMk measurable_snd)
  have hj := measurable_placed ν p P g h R hf 0
  have hk := abs_placed_le ν p P g h R f hb
  let F (e : Shift) (σ : SpinConfiguration) := X (t • e) σ - X 0 σ
  have ha := seed_averaged_sq (F := F) (P := ν.val.toMeasure) r
    (hm.sub (hj.comp measurable_snd))
    (fun e σ => (abs_sub _ _).trans (add_le_add (hk (t • e) σ) (hk 0 σ))) he
  refine le_trans (le_of_eq ?_) ha
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have hq : Measurable (fun e : Shift => X (t • e) σ) :=
    hm.comp (measurable_id.prodMk measurable_const)
  dsimp only [F]
  rw [seed_average_shift r hq (fun e => hk (t • e) σ),
    regular_eq_integral_placed _ _ _ _ _ _ _ _ _ _ hf hb]

theorem uniform_regular_cost
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (r : Seed) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n in atTop, ∀ t : ℝ, ∀ ht : 0 < t, t < τ →
      (∫ σ, (regular ν p (P n) r t ht g h R f σ - placed ν p (P n) g h R f 0 σ)^2
        ∂ν.val.toMeasure) ≤ ε := by
  obtain ⟨τ,hτ,he⟩ := uniform_displacement hc hμ hK P hR hf hb hδ hg hε
  refine ⟨τ,hτ,?_⟩
  filter_upwards [he] with n hn
  exact fun t ht h => regular_cost _ _ _ _ _ _ _ _ _ hf hb (hn t ht h)

end StressTensor.Orbit
end
