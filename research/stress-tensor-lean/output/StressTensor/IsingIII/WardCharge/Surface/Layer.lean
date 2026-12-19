module

public import StressTensor.IsingIII.WardCharge.Surface.Readout
public import StressTensor.IsingIII.WardCharge.Surface.Cutoff
import StressTensor.IsingIII.WardCharge.Surface.Polar
import StressTensor.Primary.Span

/-! At any sufficiently small positive thickness the radial transition
reads precisely the enclosed geometric action. Polar integration recovers
the outward traction on each positive ray. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {R : WightmanFamily 2}
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {A : Fin k → Tensor}
    {χ : RealTest} {g : Generator} {K : MixedKernel} {r ε : ℝ} {o : Point 2}

private theorem edge_germ {u : Point 2} (hu : radius (u - o) ≠ r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (fun v => edge r ε (radius (v - o))) =ᶠ[𝓝 u]
      fun _ => inside o r u := by
  have hc := (radius_continuous.comp (continuous_id.sub (continuous_const (y := o)))).tendsto u
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rcases hu.lt_or_gt with h | h
  · filter_upwards [self_mem_nhdsWithin, hε.eventually_lt_const (sub_pos.mpr h)] with ε hp hlt
    have hb : radius (u - o) < r - ε := by linarith only [hlt]
    filter_upwards [hc.eventually_lt_const hb] with v hv
    exact (edge_left hp hv.le).trans (ite_eq_left h).symm
  · filter_upwards [self_mem_nhdsWithin, hε.eventually_lt_const (sub_pos.mpr h)] with ε hp hlt
    have hb : r + ε < radius (u - o) := by linarith only [hlt]
    filter_upwards [hc.eventually_const_lt hb] with v hv
    exact (edge_right hp hv.le).trans (ite_eq_right h.not_gt).symm

/-- The area factor belongs to the sphere of physical radius t. -/
def radialFlux (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (o : Point 2) (t : ℝ) : ℝ :=
  t ^ 2 * ∫ w, sphereFlux K x y A g o t w ∂area

private theorem ray_integrand
    (hd : ∀ t : ℝ, 0 < t → ∀ w : Direction, ∀ i : Fin 3,
      partialTest i χ (point o t w) = deriv (edge r ε) t * normal w i)
    (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (g : Generator) {t : ℝ} (ht : 0 < t) (w : Direction) :
    integrand K x y A g χ (point o t w) =
      deriv (edge r ε) t * sphereFlux K x y A g o t w := by
  have he : strainWindow g χ (point o t w) =
      deriv (edge r ε) t • traction g (point o t w) (normal w) := by
    ext i j
    simp only [strainWindow, traction, Matrix.of_apply, hd t ht, Matrix.smul_apply, smul_eq_mul]
    ring
  change Primary.head K x y A (point o t w) (strainWindow g χ (point o t w)) = _
  rw [he, Primary.head_smul]
  rfl

/-- The radial integral is integrable even when other spheres through
insertions occur elsewhere on the ray. -/
theorem layer_integral (hi : Integrable (integrand K x y A g χ) volume)
    (hd : ∀ t : ℝ, 0 < t → ∀ w : Direction, ∀ i : Fin 3,
      partialTest i χ (point o t w) = deriv (edge r ε) t * normal w i) :
    IntegrableOn (fun t => deriv (edge r ε) t * radialFlux K x y A g o t) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), deriv (edge r ε) t * radialFlux K x y A g o t) =
        ∫ u, integrand K x y A g χ u := by
  have he : Set.EqOn (fun t => t ^ 2 * ∫ w, integrand K x y A g χ (point o t w) ∂area)
      (fun t => deriv (edge r ε) t * radialFlux K x y A g o t) (Set.Ioi 0) := by
    intro t ht
    simp only [ray_integrand hd K x y A g (show 0 < t from ht), integral_const_mul, radialFlux]
    exact mul_left_comm _ _ _
  exact ⟨(polar_integrable o hi).congr_fun he measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he).symm.trans (polar_integral o hi).symm⟩

theorem layer_reading (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hs : IsSeparated x y) (A : Fin k → Tensor) (g : Generator) (o : Point 2) (hr : 0 < r)
    (hx : ∀ i, radius (x i - o) ≠ r) (hy : ∀ j, radius (y j - o) ≠ r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      IntegrableOn (fun t => deriv (edge r ε) t * radialFlux T.kernel x y A g o t) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), deriv (edge r ε) t * radialFlux T.kernel x y A g o t) =
        enclosed Δ T.kernel x y A g (inside o r) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    eventually_all.mpr fun i => edge_germ (hx i),
    eventually_all.mpr fun j => edge_germ (hy j)] with ε hε hlt h₁ h₂
  obtain ⟨χ,hc,he,hd⟩ := radial_cutoff o hr hε hlt
  have heq : (χ : Point 2 → ℝ) = fun u => edge r ε (radius (u - o)) := funext he
  obtain ⟨hi,hw⟩ := charge_enclosed h hℓ hC hT hs A g hc (inside o r)
    (fun i => by rw [heq]; exact h₁ i) (fun j => by rw [heq]; exact h₂ j)
  exact ⟨(layer_integral hi hd).1, (layer_integral hi hd).2.trans hw⟩

end StressTensor.IsingIII.WardCharge.Surface
end
