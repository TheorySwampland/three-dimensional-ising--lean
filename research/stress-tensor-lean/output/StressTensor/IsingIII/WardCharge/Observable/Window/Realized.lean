module

public import StressTensor.Lower.Window.Grid
public import StressTensor.Lower.Window.Point

/-! A single shell prediction tests a magnetic monomial of arbitrary degree.
Only the distance from the stress support matters. Magnetic windows may
overlap or coincide, and the empty product is included. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open MeasureTheory Filter QFTInfra.Foundation StressTensor.Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {z : ℝ → NormalizationFactor} {ρ : ℝ}
    {L : ℝ → ℝ × ℝ} {B : Lower.Insertion μ} {H : Point 2 → Tensor}
    {m : ℕ} {f : Fin m → RealTest}

private def windowEntry (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (L : ℝ → ℝ × ℝ) (H : Point 2 → Tensor) (f : Fin m → RealTest) (b : ℝ) (o : Site) : ℝ :=
  ∫ σ, stress (L b⁻¹) b o (H (latticePoint b o)) σ *
    (∏ i, (z b : ℝ) * rawMagnetization b σ (f i)) ∂ν.val.toMeasure

private theorem entry_zero {b : ℝ} {o : Site} (hh : H (latticePoint b o) = 0) :
    windowEntry ν z L H f b o = 0 := by
  simp [windowEntry, stress, hh, contract]

private theorem sum_entry (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (L : ℝ → ℝ × ℝ) (H : Point 2 → Tensor) (f : Fin m → RealTest)
    {b : ℝ} (hb : 0 < b) :
    (∑' o, b^3 * windowEntry ν z L H f b o) = smearedMoment ν z (L b⁻¹) b H f := by
  apply tsum_congr
  intro o
  rw [windowEntry, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [stress, contract_comm, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 hb.ne')]

private theorem outer_product (ha : IsVanishingMesh a) (z : ℝ → NormalizationFactor)
    {x : Point 2} {o : ℕ → Site}
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x)) (hρ : 0 < ρ)
    (hf : IsCompactFamily f) (he : ∀ i, ∀ y ∈ tsupport ⇑(f i), ρ < ‖y - x‖) :
    ∀ᶠ j in atTop, SpinLocal (Kernel.outer a o ρ j)
      (fun σ => ∏ i, (z (a j) : ℝ) * rawMagnetization (a j) σ (f i)) := by
  have hu := eventually_all.mpr fun i =>
    Lower.Window.outer_local ha z ho hρ (hf i) (he i)
  filter_upwards [hu] with j hj
  intro σ τ hστ
  exact Finset.prod_congr rfl (fun i _ => hj i σ τ hστ)

/-- Integrate along one realization with a strongly convergent magnetic
reading. Passing to a moving subsequence preserves the same reading and
the same limiting vector, including its physical scale. -/
theorem realized_window (w : Realization ν p a μ) (h : StressAt ν p μ L B)
    {u : ℕ → Lp ℝ 2 (law μ)} {v : Lp ℝ 2 μ.toMeasure} {c : ℝ}
    (hu : ∀ᶠ j in atTop, u j =ᵐ[law μ] fun ω =>
      ∏ i, (z (a j) : ℝ) * rawMagnetization (a j) (w.spin j ω) (f i))
    (hv : v =ᵐ[μ.toMeasure] fun φ => ∏ i, φ (f i))
    (ht : Tendsto u atTop (𝓝 (bulkMap μ (c • v))))
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (hρ : 0 < ρ)
    (hc : ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), ρ < ‖y - x‖) :
    Tendsto (fun j => smearedMoment ν z (L (a j)⁻¹) (a j) H f) atTop
      (𝓝 (c * ∫ x, ∫ φ, B x ρ (H x) φ * (∏ i, φ (f i)) ∂μ.toMeasure)) := by
  have hpair (X : Lp ℝ 2 μ.toMeasure) :
      (∫ φ, X φ * (∏ i, φ (f i)) ∂μ.toMeasure) = ⟪X, v⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv] with φ hφ
    rw [hφ, Real.inner_apply]
  simp only [hpair, ← integral_const_mul]
  suffices along : Lower.Window.Along a (fun j => windowEntry ν z L H f (a j))
      (fun x => c * ⟪B x ρ (H x), v⟫) by
    refine (along.integral w.limit.1 hH.1.isCompact
      (fun _ _ hy => entry_zero (image_eq_zero_of_notMem_tsupport hy)) ?_).congr
      (fun j => sum_entry ν z L H f (w.limit.1.1 j))
    intro j
    obtain ⟨S, hS⟩ := Agreement.finite_tensor (w.limit.1.1 j) hH
    exact ⟨S, fun y hy => entry_zero (hS y hy)⟩
  intro s hs x o ho
  by_cases hx : x ∈ tsupport H
  · let r := w.comp hs
    have hm := Lower.Window.moving_pull r h (o := o) ho hρ
      (A := fun j => H (latticePoint (a (s j)) (o j))) (M := H x)
      (fun i k => ((hH.2.2 i k).continuous.tendsto _).comp ho)
    have he := hm.inner (𝕜 := ℝ) (ht.comp hs)
    rw [LinearIsometry.inner_map_map, real_inner_smul_right] at he
    refine he.congr' ?_
    filter_upwards [hs.eventually hu, outer_product r.limit.1 z (o := o) ho hρ hf (hc x hx),
      layer_large r.limit.1 hρ] with j hj hp hlarge
    let hst := stress_local (L (a (s j))⁻¹) (a (s j)) (o j) (H (latticePoint (a (s j)) (o j)))
    exact (inner_of_sample (r.measure j)
      (Reads.measurable (forecast_local ν (layer ρ (a (s j))) (o j) _)) (Reads.measurable hp)
      (pull_ae r j ρ hst) hj).trans (replace_one ν hlarge hst hp
        (fun _ hy => (Kernel.mem_outer.mp hy).2))
  obtain ⟨T, hT⟩ := Lower.Window.linear_of_stress w h x ρ hρ
  dsimp only
  rw [image_eq_zero_of_notMem_tsupport hx, hT, map_zero, inner_zero_left, mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ho.eventually ((isClosed_tsupport H).isOpen_compl.mem_nhds hx)] with j hj
  exact (entry_zero (image_eq_zero_of_notMem_tsupport hj)).symm

end StressTensor.IsingIII.WardCharge.Observable
end
