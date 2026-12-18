module

public import StressTensor.KernelGerm.Screen

/-! The two error parameters are independent. We first choose a region
with negligible additional projection, then select a finite report inside
it at the desired accuracy. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Mixing UniqueCFT.Entropy.Kosaki
open UniqueCFT.Coupling (localField localField_le localField_mono law limit_law)
open StressTensor.KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A T : ℕ → Finset Site} {U W : Set (Point 2)} {r : Realization ν p a μ}
    {k : ℕ → ℕ} {x y : Lp ℝ 2 μ.toMeasure} {s : Set TemperedField}
    {F B G : ℕ → SpinConfiguration → ℝ}

theorem ProjectsTo.test (h : ProjectsTo r A k x y) (hk : Tendsto k atTop atTop)
    (hf : Represents r A x F)
    (hl : Localizes r A U W) (hz : (space μ U).starProjection y = 0)
    (hb : EventAt r A k s B) (hs : MeasurableSet[localField U] s)
    {D : Set (Point 2)} (hd : IsCompact D) (hdw : D ⊆ W)
    (ht : ∀ n, ∀ i ∈ T n, latticePoint (a n) i ∈ D)
    (lg : ∀ n, SpinLocal (T n) (G n)) (hg : ∀ n τ, |G n τ| ≤ 1)
    {b : Lp ℝ 2 μ.toMeasure}
    (he : ∀ᵐ ω ∂law μ, Tendsto (fun n => B (k n) (r.spin (k n) ω) * G (k n) (r.spin (k n) ω))
      atTop (𝓝 (bulkMap μ b ω))) :
    ⟪b, y⟫ = 0 := by
  by_contra hne
  have he' : 0 < |⟪b, y⟫| / 4 := div_pos (abs_pos.mpr hne) (by norm_num)
  obtain ⟨V, hv, hm, hscreen⟩ := hl y hz _ he'
  obtain ⟨L⟩ := hscreen D hd hdw T ht _ he'
  have hh := h.pair_bound hf hb (localField_mono hv _ hs)
    (Sensor.comp (mΞ := localField V) L hk) lg hg he'
  have hp := le_of_tendsto (h.pair_limit hf hb lg hg he).abs hh
  linarith only [hp, hm, he']

/-- A bounded remote cylinder multiplied by any local event has zero
pairing with the residual. No assertion about pointwise strong convergence
of that residual is needed. -/
theorem ProjectsTo.cylinder (h : ProjectsTo r A k x y) (hk : Tendsto k atTop atTop)
    (hf : Represents r A x F) (hc : Covers a A U)
    (hl : Localizes r A U W) (hz : (space μ U).starProjection y = 0)
    (hs : MeasurableSet[localField U] s)
    {g : Lp ℝ 2 μ.toMeasure} (hg : g ∈ cylinderSet μ W) :
    (∫ ξ, y ξ * (s.indicator (fun _ => (1:ℝ)) ξ * g ξ) ∂μ.toMeasure) = 0 := by
  obtain ⟨m, f, H, C, hsup, hcon, hbound, heq⟩ := hg
  let D := ⋃ i, tsupport ⇑(f i)
  have hd : IsCompact D := isCompact_iUnion fun i => (hsup i).1
  have hdw : D ⊆ W := Set.iUnion_subset fun i => (hsup i).2
  have hf' (i : Fin m) : HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ D :=
    ⟨(hsup i).1, Set.subset_iUnion (fun j => tsupport ⇑(f j)) i⟩
  obtain ⟨T, G, u, ht, lg, bg, hu, heu⟩ := r.cylinder f hf' hcon hbound heq
  obtain ⟨B, i, hi, hb⟩ := realize_event r hc hk hs
  obtain ⟨j, hj, hj'⟩ := ae_sample (r := r) hu heu (hk.comp hi.tendsto_atTop)
  let d := |C| + 1
  have hd' : 0 < d := by unfold d; positivity
  let I := s.indicator (fun _ => (1 : ℝ))
  let Y (ξ : TemperedField) := I ξ * (d⁻¹ * cylinderTest f H ξ)
  have mi : Measurable I := measurable_const.indicator (localField_le _ _ hs)
  have mY : Measurable Y :=
    mi.mul (measurable_const.mul (continuous_cylinderTest f hcon).measurable)
  have bound {v : ℝ} (hv : |v| ≤ C) : |d⁻¹ * v| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hd'), inv_mul_le_iff₀ hd', mul_one]
    exact hv.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  have by' (ξ) : |Y ξ| ≤ 1 := by
    unfold Y
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (bound (hbound _))
    by_cases hs' : ξ ∈ s <;> simp [I, hs']
  obtain ⟨b, _, _, he⟩ := bounded_lpMeas (μ := μ.toMeasure) le_rfl zero_le_one mY by'
  have hm : ⟪b, y⟫ = 0 := by
    refine ((h.comp hi.tendsto_atTop).comp hj.tendsto_atTop).test
      ((hk.comp hi.tendsto_atTop).comp hj.tendsto_atTop) hf hl hz (hb.comp hj.tendsto_atTop)
      hs hd hdw ht (G := fun n τ => d⁻¹ * G n τ) ?_ (fun n τ => bound (bg n τ)) ?_
    · intro n σ τ hw
      exact congrArg (d⁻¹ * ·) (lg n σ τ hw)
    have hb' : bulkMap μ b =ᵐ[law μ] fun ω => Y ω.1 :=
      (Lp.coeFn_compMeasurePreserving b (limit_law μ)).trans
        ((limit_law μ).quasiMeasurePreserving.ae_eq_comp he)
    have hg' : bulkMap μ g =ᵐ[law μ] fun ω => cylinderTest f H ω.1 :=
      (Lp.coeFn_compMeasurePreserving g (limit_law μ)).trans
        ((limit_law μ).quasiMeasurePreserving.ae_eq_comp heq)
    filter_upwards [hb', hg', (hb.comp hj.tendsto_atTop).limit, hj'] with ω h₁ h₂ h₃ h₄
    rw [h₁]
    rw [h₂] at h₄
    exact h₃.mul (h₄.const_mul _)
  calc
    _ = d * ⟪b,y⟫ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [he, heq] with ξ hξ hv
      rw [hξ, hv, Real.inner_apply]
      change y ξ * (I ξ * cylinderTest f H ξ) = d * (Y ξ * y ξ)
      unfold Y
      field_simp
    _ = 0 := by rw [hm, mul_zero]

end StressTensor.KernelGerm
end
