module

public import UniqueCFT.Lattice.Transfer.ExponentialMoment
public import UniqueCFT.Analysis.Coupling.Positive

/-!
# Strong L² convergence of real magnetic exponentials

The same joint realization works for every compact signed probe.
Only the bounded truncations enter the sampling theorem. Laplace
convergence at the doubled probe then removes the truncation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer.Realization

open MeasureTheory Filter Coupling Entropy.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private def expCap (f : RealTest) (k : ℕ) : BoundedContinuousFunction TemperedField ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun φ : TemperedField => min (k : ℝ) (Real.exp (φ f)), continuous_const.min
      (Real.continuous_exp.comp (continuous_eval_const f))⟩ (k : ℝ) fun φ ψ => by
    change dist (min (k : ℝ) (Real.exp (φ f))) (min (k : ℝ) (Real.exp (ψ f))) ≤ (k : ℝ)
    rw [Real.dist_eq]
    have h (x : ℝ) : 0 ≤ min (k : ℝ) (Real.exp x) :=
      le_min (Nat.cast_nonneg k) (Real.exp_pos _).le
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (h _)).trans (min_le_left _ _),
        (sub_le_self _ (h _)).trans (min_le_left _ _)⟩

theorem exp_limit (w : Realization ν p a μ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ (u : ℕ → Lp ℝ 2 (law μ)) (v : Lp ℝ 2 μ.toMeasure),
      (∀ n, u n =ᵐ[law μ] fun ω => Real.exp (w.field n ω f)) ∧
      (v =ᵐ[μ.toMeasure] fun φ => Real.exp (φ f)) ∧
      Tendsto u atTop (𝓝 (bulkMap μ v)) := by
  let u := fun n => (w.exp_mem f n).toLp _
  let v := (field_exp_mem w.limit f hf).toLp _
  have hu (n : ℕ) : u n =ᵐ[law μ] fun ω => Real.exp (w.field n ω f) :=
    (w.exp_mem f n).coeFn_toLp
  have hv : v =ᵐ[μ.toMeasure] fun φ => Real.exp (φ f) :=
    (field_exp_mem w.limit f hf).coeFn_toLp
  have hv' : bulkMap μ v =ᵐ[law μ] fun ω => Real.exp (ω.1 f) :=
    (Lp.coeFn_compMeasurePreserving v (limit_law μ)).trans
      ((limit_law μ).quasiMeasurePreserving.ae_eq_comp hv)
  refine ⟨u, v, hu, hv, tendsto_nonneg_of_caps ?_ ?_ ?_ ?_⟩
  · intro n
    filter_upwards [hu n] with ω hω
    rw [hω]
    exact (Real.exp_pos _).le
  · filter_upwards [hv'] with ω hω
    rw [hω]
    exact (Real.exp_pos _).le
  · rw [norm_sq_eq hv']
    exact (w.exp_second f hf).congr fun n => (norm_sq_eq (hu n)).symm
  · intro k
    let g := expCap f k
    let x := BoundedContinuousFunction.toLp 2 μ.toMeasure ℝ g
    have hx : x =ᵐ[μ.toMeasure] ⇑g := BoundedContinuousFunction.coeFn_toLp 2 μ.toMeasure ℝ g
    refine ⟨fun n => boundedSample (law μ) (w.measurable_field n) g, bulkMap μ x,
      ?_, ?_, w.sample_limit g hx⟩
    · intro n
      filter_upwards [boundedSample_ae (P := law μ) (w.measurable_field n) g, hu n]
        with ω hω he
      rw [hω, he]
      rfl
    · have hy : bulkMap μ x =ᵐ[law μ] g ∘ Prod.fst :=
        (Lp.coeFn_compMeasurePreserving x (limit_law μ)).trans
          ((limit_law μ).quasiMeasurePreserving.ae_eq_comp hx)
      filter_upwards [hy, hv'] with ω hω he
      rw [hω, he]
      rfl

end UniqueCFT.Transfer.Realization

end
