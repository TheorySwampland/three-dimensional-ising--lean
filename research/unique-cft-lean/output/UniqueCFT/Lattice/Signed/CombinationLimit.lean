module

public import UniqueCFT.Lattice.Signed.CombinationLinear
public import UniqueCFT.Lattice.Transfer.Exponential

/-! Strong convergence of the odd readings and their finite sums on the
same realization as the positive-distance kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer.Realization

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Coupling Mixing
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private theorem odd_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → TemperedField}
    {u v : Lp ℝ 2 P} {f : RealTest} (hu : u =ᵐ[P] fun ω => Real.exp (X ω f))
    (hv : v =ᵐ[P] fun ω => Real.exp (X ω (-f))) :
    ⇑((2 : ℝ)⁻¹ • (u - v)) =ᵐ[P] fun ω => Real.sinh (X ω f) := by
  filter_upwards [hu, hv, Lp.coeFn_smul (2 : ℝ)⁻¹ (u-v), Lp.coeFn_sub u v]
    with ω h₁ h₂ hs hd
  rw [hs, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply, h₁, h₂, map_neg,
    Real.sinh_eq, div_eq_inv_mul]

theorem sinh_limit (w : Realization ν p a μ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ (u : ℕ → Lp ℝ 2 (law μ)) (v : Lp ℝ 2 μ.toMeasure),
      (∀ n, u n =ᵐ[law μ] fun ω => Real.sinh (w.field n ω f)) ∧
      (v =ᵐ[μ.toMeasure] fun φ => Real.sinh (φ f)) ∧
      Tendsto u atTop (𝓝 (bulkMap μ v)) := by
  obtain ⟨u, v, hu, hv, ht⟩ := w.exp_limit f hf
  obtain ⟨x, y, hx, hy, hs⟩ := w.exp_limit (-f) hf.neg
  refine ⟨fun n => (2 : ℝ)⁻¹ • (u n - x n), (2 : ℝ)⁻¹ • (v - y),
    fun n => odd_exp (X := w.field n) (hu n) (hx n), odd_exp (X := id) hv hy, ?_⟩
  rw [map_smul, map_sub]
  exact (ht.sub hs).const_smul _

variable {k : ℕ} {n : ℕ → ℕ}

private theorem sum_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Fin k → Lp ℝ 2 P} {G : Fin k → Ω → ℝ}
    (c : Fin k → ℝ) (he : ∀ i, u i =ᵐ[P] G i) :
    ⇑(∑ i, c i • u i) =ᵐ[P] fun ω => ∑ i, c i * G i ω := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • u i),
    ae_all_iff.mpr he, ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (u i))] with ω hs h h'
  rw [hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h' i, Pi.smul_apply, h i, smul_eq_mul]

theorem sinhSum_limit (w : Realization ν p (fun j => (n j : ℝ)⁻¹) μ)
    (f : Fin k → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i)) (c : Fin k → ℝ) :
    ∃ (u : ℕ → Lp ℝ 2 (law μ)) (v : Lp ℝ 2 μ.toMeasure),
      (∀ j, u j =ᵐ[law μ] fun ω => sinhSum ν p (n j) f c (w.spin j ω)) ∧
      (v =ᵐ[μ.toMeasure] fun φ => ∑ i, c i * Real.sinh (φ (f i))) ∧
      Tendsto u atTop (𝓝 (bulkMap μ v)) := by
  choose u v hu hv ht using fun i => w.sinh_limit (f i) (hf i)
  refine ⟨fun j => ∑ i, c i • u i j, ∑ i, c i • v i,
    fun j => sum_ae (u := fun i => u i j) c (fun i => hu i j), sum_ae c hv, ?_⟩
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ => (ht i).const_smul (c i)

end UniqueCFT.Transfer.Realization

end
