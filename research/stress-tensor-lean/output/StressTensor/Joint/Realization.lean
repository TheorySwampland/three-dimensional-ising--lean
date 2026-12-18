module

public import StressTensor.Joint.Envelope
public import StressTensor.Joint.Spacing
public import StressTensor.Joint.Convergence

/-! On a common magnetic realization, strong one-slot predictions pass
through every finite product at separated centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open scoped Topology

variable {ι : Type*} {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {ρ : ℝ}

theorem forecast_cap (w : Realization ν p a μ)
    {o : ℕ → Site} {F : ℕ → SpinConfiguration → ℝ}
    (hf : ∀ j, SpinLocal (stencil (o j)) (F j))
    {v : ℝ → Lp ℝ 2 μ.toMeasure}
    (ht : ∀ s : ℝ, 0 < s →
      Tendsto (fun j => pull w j s (hf j)) atTop (𝓝 (bulkMap μ (v s))))
    (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ σ, |forecast ν (layer ρ (a j)) (o j) (F j) σ| ≤ C := by
  obtain ⟨b,K,hb,hK,he⟩ := exists_forecast_envelope ν
  obtain ⟨s,hs,hj⟩ := inner_layer w.limit.1 hρ b (by omega)
  refine ⟨K * (‖bulkMap μ (v s)‖ + 1), ?_⟩
  filter_upwards [hj, (ht s hs).norm.eventually_le_const (lt_add_one _)] with j hsep hbound
  exact fun σ => (he _ _ _ hsep.1 hsep.2 _ (hf j) σ).trans
    (mul_le_mul_of_nonneg_left ((forecast_mean_le w j s (hf j)).trans hbound) hK.le)

theorem forecast_convergence (w : Realization ν p a μ)
    {o : ℕ → Site} {F : ℕ → SpinConfiguration → ℝ}
    (hf : ∀ j, SpinLocal (stencil (o j)) (F j))
    {v : Lp ℝ 2 μ.toMeasure}
    (ht : Tendsto (fun j => pull w j ρ (hf j)) atTop (𝓝 (bulkMap μ v))) :
    TendstoInMeasure (law μ)
      (fun j ω => forecast ν (layer ρ (a j)) (o j) (F j) (w.spin j ω))
      atTop (fun ω => v ω.1) :=
  (tendstoInMeasure_of_tendsto_Lp ht).congr (fun j => pull_ae w j ρ (hf j))
    (Lp.coeFn_compMeasurePreserving v (limit_law μ))

theorem pull_integral {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {σ : Ω → Ξ} (hσ : MeasurePreserving σ P Q)
    {f : Ξ → ℝ} (hf : AEStronglyMeasurable f Q) :
    (∫ ω, f (σ ω) ∂P) = ∫ τ, f τ ∂Q := by
  rw [← hσ.map_eq] at hf ⊢
  exact (integral_map hσ.measurable.aemeasurable hf).symm

variable [Fintype ι]

/-- Strong convergence at fixed outer radii is used slotwise. Uniform
integrability follows from the same hypothesis at smaller radii. -/
theorem forecast_product_limit (w : Realization ν p a μ)
    {o : ι → ℕ → Site} {F : ι → ℕ → SpinConfiguration → ℝ}
    (hf : ∀ i j, SpinLocal (stencil (o i j)) (F i j))
    {v : ι → ℝ → Lp ℝ 2 μ.toMeasure}
    (ht : ∀ i s, 0 < s →
      Tendsto (fun j => pull w j s (hf i j)) atTop (𝓝 (bulkMap μ (v i s))))
    (hρ : 0 < ρ) :
    Tendsto (fun j => ∫ σ, ∏ i, forecast ν (layer ρ (a j)) (o i j) (F i j) σ
      ∂ν.val.toMeasure) atTop (𝓝 (∫ φ, ∏ i, v i ρ φ ∂μ.toMeasure)) := by
  let G (i : ι) (j : ℕ) := forecast ν (layer ρ (a j)) (o i j) (F i j)
  have hg (i : ι) (j : ℕ) : Measurable (G i j) :=
    Reads.measurable (forecast_local ν _ _ _)
  have hm (i : ι) (j : ℕ) : AEStronglyMeasurable (fun ω => G i j (w.spin j ω)) (law μ) :=
    ((hg i j).comp (w.measure j).measurable).aestronglyMeasurable
  have hb (i : ι) : ∃ C : ℝ, ∀ᶠ j in atTop, ∀ ω, |G i j (w.spin j ω)| ≤ C := by
    obtain ⟨C,hC⟩ := forecast_cap w (hf i) (v := v i) (ht i) hρ
    exact ⟨C, hC.mono fun j hj ω => hj (w.spin j ω)⟩
  have h := product_tendsto (P := law μ) (f := fun i j ω => G i j (w.spin j ω))
    (g := fun i ω => v i ρ ω.1) hm
    (fun i => forecast_convergence w (hf i) (ht i ρ hρ)) hb
  have hev : (∫ ω, ∏ i, v i ρ ω.1 ∂law μ) = ∫ φ, ∏ i, v i ρ φ ∂μ.toMeasure :=
    pull_integral (limit_law μ) (f := fun φ => ∏ i, v i ρ φ)
      (Finset.aestronglyMeasurable_fun_prod _ fun i _ => Lp.aestronglyMeasurable (v i ρ))
  rw [hev] at h
  refine h.congr fun j => ?_
  exact pull_integral (w.measure j) (f := fun σ => ∏ i, G i j σ)
    (Finset.aestronglyMeasurable_fun_prod _ fun i _ => (hg i j).aestronglyMeasurable)

/-- Lattice product limit along the realization. The right side uses a
common shell radius but contains no microscopic parameters. -/
theorem joint_limit (w : Realization ν p a μ)
    {o : ι → ℕ → Site} {F : ι → ℕ → SpinConfiguration → ℝ}
    (hf : ∀ i j, SpinLocal (stencil (o i j)) (F i j))
    {v : ι → ℝ → Lp ℝ 2 μ.toMeasure}
    (ht : ∀ i s, 0 < s →
      Tendsto (fun j => pull w j s (hf i j)) atTop (𝓝 (bulkMap μ (v i s))))
    {x : ι → Point 2} (ho : ∀ i, Tendsto (fun j => latticePoint (a j) (o i j)) atTop (𝓝 (x i)))
    (hρ : 0 < ρ) (hx : Apart x ρ) :
    Tendsto (fun j => ∫ σ, ∏ i, F i j σ ∂ν.val.toMeasure)
      atTop (𝓝 (∫ φ, ∏ i, v i ρ φ ∂μ.toMeasure)) := by
  refine (forecast_product_limit w hf ht hρ).congr' ?_
  filter_upwards [layer_large w.limit.1 hρ,
    hx.eventually (o := fun j i => o i j) w.limit.1 hρ ho] with j hj he
  exact (expectation_product ν hj _ _ (fun i => hf i j) he).symm

end StressTensor.Joint
end
