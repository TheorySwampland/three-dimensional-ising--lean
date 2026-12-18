module

public import StressTensor.Cone.Control
public import StressTensor.Cone.Limit
public import StressTensor.Color.Integral
public import StressTensor.ParityBridge.Fubini

/-! Read each branch using two successive unit-mass integrations. The
inner probes read magnetic points and the outer probes localize the
centers of the folded orbits. No interchange of singular limits occurs. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter Metric MeasureTheory UniqueCFT.Radial UniqueCFT.Sampling
open StressTensor.Orbit StressTensor.Shear StressTensor.Separation
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t ε δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y u : Space μ} {n k : ℕ} {q : Config 2 n} {d : Fin k → Fin 4}

theorem point_estimate (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hu : Mode hcf.1 Δ u)
    (hb : Color.Reads (Element.point hμ hcf.1 u)) (ht : 0 ≤ t)
    (seed : Seed) (hq : Function.Injective q) (ha : ∀ i, q i ∈ annulus t) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ (s : ℝ) (hs : 0 < s), s ≤ δ →
      ∀ z : Config 2 n, dist z q ≤ δ →
      |(∫ ω, border hcf.1 t x y ω * ∏ i, ω (bump seed s hs (z i)) ∂μ.toMeasure) -
        exp (-3*t) * Element.matrix hμ hcf.1 x y u (List.ofFn q)| ≤ exp (-3*t) * ε := by
  filter_upwards [control hμ hcf hx hy hu seed hq ha he] with δ hδ
  intro s hs hl z hz
  let F : Fin n → RealTest := fun i => bump seed s hs (z i)
  obtain ⟨hA,hD,hM⟩ := hδ s hs hl z hz
  obtain ⟨hi,hI⟩ := Color.sandwich_integral hμ hcf hx hy hu hb ht (f := F)
    (fun i => bump_compact _ _ _ _) hA hD
  rw [border_integral,hI,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (mass_estimate
    (w := UniqueCFT.productWeight F) (F := fun w => Element.matrix hμ hcf.1 x y u (List.ofFn w))
    (fun w => Finset.prod_nonneg fun i _ => bump_nonneg seed hs _ _)
    (prod_mass (fun _ => bump_mass seed hs _)) hi hM) (exp_pos _).le

variable {z : Config 2 k}

theorem bump_window (seed : Seed) (hδ : 0 < δ)
    (hd : ∀ i, d i ≠ 0) (hz : ∀ i, closedBall (z i) δ ⊆ region t) :
    ∀ i, Window (d i) (‖z‖ + δ) ⇑(bump seed δ hδ (z i)) := by
  intro i
  have hp : Probe (bump seed δ hδ (z i)) :=
    ⟨bump_compact _ _ _ _,bump_nonneg seed hδ _,fun _ h => (hz i (bump_subset seed hδ _ h)).1⟩
  refine Window.of_probe (hd i) (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ) hp ?_
  intro y hy
  rw [add_comm ‖z‖ δ]
  exact (show ‖y‖ ≤ ‖y-z i‖ + ‖z i‖ by
    simpa only [sub_add_cancel] using norm_add_le (y-z i) (z i)).trans
    (add_le_add (bump_support seed δ hδ (z i) y hy) (norm_le_pi_norm z i))

theorem branch_estimate (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Element.point hμ hcf.1 u)) (ht : 0 ≤ t)
    (seed : Seed) (hd : ∀ i, d i ≠ 0) (hz : ∀ i, z i ∈ region t)
    (ha : Pairwise fun i j => Apart (z i) (z j)) (he : 0 < ε) (g : Fin k → Fin 4) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ hδ : 0 < δ, ∀ {R : ℝ},
      (∀ i, Window (d i) R ⇑(bump seed δ hδ (z i))) → 0 < R →
      ∀ (s : ℝ) (hs : 0 < s), s ≤ δ →
      |(∫ w : Config 2 k, (∏ i, bump seed δ hδ (z i) (w i)) *
        (∫ ω, border hcf.1 t x y ω *
          ∏ j, ω (bump seed s hs (configuration w d g j)) ∂μ.toMeasure)
          ∂configurationVolume R k) -
        exp (-3*t) * Element.matrix hμ hcf.1 x y u (List.ofFn (configuration z d g))| ≤
          exp (-3*t) * ε := by
  have hq := configuration_injective (fun i => (hz i).1) ha hd g
  have hA := configuration_annulus (fun i => (hz i).2) d g
  filter_upwards [point_estimate hμ hcf hx.2 hy.2 hu hb ht seed hq hA he] with δ h
  intro hδ R hw hR s hs hl
  obtain ⟨B,hB⟩ := border_bound hx hy t
  have hi := integrable_smooth_branch hμ seed s hs hw hR (border_measurable _ _ _ _) hB g
  let F := fun i => bump seed δ hδ (z i)
  refine mass_estimate (w := UniqueCFT.productWeight F)
    (fun w => Finset.prod_nonneg fun i _ => bump_nonneg seed hδ _ _)
    (local_prod_mass (fun _ => bump_mass seed hδ _) (fun i => (hw i).support)) hi ?_
  intro w hw'
  exact h s hs hl _ (configuration_dist hδ.le (bump_product_dist seed hδ hw') d g)

end StressTensor.Cone
end
