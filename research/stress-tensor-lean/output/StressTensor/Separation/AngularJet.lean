module

public import StressTensor.Separation.Diagonal
public import StressTensor.Separation.Shift
import Mathlib.Tactic.Ring

/-! Exact evaluation of the differentiated fixed-radius state in each
projected level. The coefficient of a given level is independent of the
order of the angular derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter UniqueCFT.Radial Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hcf : IsConformalField μ Δ}
    {V : ℂ → ℂ → ℂ} {H : ℂ → ℂ} {X Y : ℂ → Space μ}

def polarJet (m : ℕ) (s : ℝ) (k : ℤ) (θ : ℝ) :=
  jet m (fun t : ℝ => angularPower s k (1 + (t : ℂ) * wave 1 θ))

theorem polarJet_extract (m : ℕ) (Δ q : ℝ) (k : ℤ) :
    extract m (polarJet m (q-2*Δ) k) = coeff ((q + (k : ℝ))/2 - Δ) m := by
  change topJet m (fun z => angularPower _ k (1 + z)) = _
  rw [topJet_polar]
  congr 1
  ring

theorem polarJet_zero (m : ℕ) (Δ : ℝ) :
    extract m (polarJet m (-2*Δ) 0) = coeff (-Δ) m := by
  simpa using polarJet_extract m Δ 0 0

theorem polar_line_smooth (s : ℝ) (k : ℤ) (θ : ℝ) (m : ℕ) :
    ContDiffAt ℝ m (fun t : ℝ => angularPower s k (1 + (t : ℂ) * wave 1 θ)) 0 := by
  exact ((factor_analytic _ _).contDiffAt.mul (factor_analytic _ _).contDiffAt).congr_of_eventuallyEq
    (angularPower_line s k θ)

theorem translated_wave_near (θ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, annulus (1 + (t : ℂ) * wave 1 θ) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * wave 1 θ) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mul_const (wave 1 θ)
  exact ht.eventually annulus_near

theorem Polar.innerJet_zero (h : Polar hμ hcf V H X Y) (m : ℕ) (θ : ℝ) :
    ∀ᶠ v : ℂ in 𝓝 0, (⟪component hcf.1 0 (innerJet m X θ),Y v⟫ : ℂ) =
      H v * polarJet m (-2*Δ) 0 θ := by
  filter_upwards [h.vacuum] with v hv
  rw [← inner_map_jet (h.inner m), polarJet, ← jet_const_mul (polar_line_smooth _ _ _ _)]
  apply jet_congr
  filter_upwards [translated_wave_near θ] with t ht
  rw [hv _ ht, angularPower, wave_zero, mul_one, mul_comm]
  rfl

theorem Polar.innerJet_positive (h : Polar hμ hcf V H X Y) (m : ℕ) (θ : ℝ)
    {q : ℝ} (hq : 0 < q) (v : ℂ) :
    (⟪component hcf.1 q (innerJet m X θ),Y v⟫ : ℂ) =
      ∑ k ∈ band q, channel hμ hcf X Y q k v * polarJet m (q-2*Δ) k θ := by
  let f := fun k (t : ℝ) => channel hμ hcf X Y q k v *
    angularPower (q-2*Δ) k (1 + (t : ℂ) * wave 1 θ)
  have hf (k : ℤ) : ContDiffAt ℝ m (f k) 0 :=
    contDiffAt_const.mul (polar_line_smooth _ _ _ _)
  rw [← inner_map_jet (h.inner m)]
  refine Eq.trans (jet_congr (g := fun t => ∑ k ∈ band q, f k t) ?_) ?_
  · exact (translated_wave_near θ).mono fun t ht => h.polar_component hq ht v
  rw [jet_sum (fun k _ => hf k)]
  exact Finset.sum_congr rfl fun k _ => jet_const_mul (polar_line_smooth _ _ _ _) _

theorem Polar.vacuum_off (h : Polar hμ hcf V H X Y) (m n : ℕ) :
    extract m (fun θ => radialCoefficient n
      (fun r => (⟪component hcf.1 0 (innerJet m X θ),Y r⟫ : ℂ))) =
      jet n (fun r : ℝ => H r) * coeff (-Δ) m := by
  have hH : ContDiffAt ℝ n (fun r : ℝ => H r) 0 :=
    ContDiffAt.comp 0 (g := H) (f := Complex.ofReal) (by simpa using h.smooth n)
      Complex.ofRealCLM.contDiff.contDiffAt
  have he (θ : ℝ) := radial_congr (n := n)
    (f := fun r => (⟪component hcf.1 0 (innerJet m X θ),Y r⟫ : ℂ))
    (g := fun r => H r * polarJet m (-2*Δ) 0 θ)
    (real_radius.eventually (h.innerJet_zero m θ))
  simp_rw [he, radial_mul_const, radial_taylor hH]
  rw [extract_const_mul, polarJet_zero]

def radialChannel (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (X Y : ℂ → Space μ) (n : ℕ) (q : ℝ) (k : ℤ) :=
  radialCoefficient n (fun r => power q r * channel hμ hcf X Y q k r)

theorem Polar.positive_off (h : Polar hμ hcf V H X Y) (m n : ℕ)
    {q : ℝ} (hq : 0 < q) :
    extract m (fun θ => radialCoefficient n (fun r => power q r *
      (⟪component hcf.1 q (innerJet m X θ),Y r⟫ : ℂ))) =
      ∑ k ∈ band q, radialChannel hμ hcf X Y n q k *
        coeff ((q + (k : ℝ))/2 - Δ) m := by
  have he (θ : ℝ) : radialCoefficient n (fun r => power q r *
      (⟪component hcf.1 q (innerJet m X θ),Y r⟫ : ℂ)) =
      ∑ k ∈ band q, radialChannel hμ hcf X Y n q k * polarJet m (q-2*Δ) k θ := by
    simp_rw [h.innerJet_positive m θ hq, Finset.mul_sum,
      ← mul_assoc (power q _) (channel hμ hcf X Y q _ _)]
    rw [radial_sum _ _ (fun k r => power q r * channel hμ hcf X Y q k r *
      polarJet m (q-2*Δ) k θ)]
    exact Finset.sum_congr rfl fun k _ => radial_mul_const _ _ _
  simp_rw [he]
  rw [extract_sum _ _ (fun k θ => radialChannel hμ hcf X Y n q k * polarJet m (q-2*Δ) k θ)]
  simp only [extract_const_mul, polarJet_extract]

end StressTensor.Separation
end
