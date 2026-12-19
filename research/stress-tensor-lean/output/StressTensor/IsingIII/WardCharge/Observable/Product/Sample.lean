module

public import StressTensor.IsingIII.WardCharge.Observable.Product.Clip
public import UniqueCFT.Lattice.Transfer.ExponentialMoment

/-! A continuous field observable with convergent second moments lifts to
strong L² convergence on the same realization as the bounded samples. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Entropy.Transfer
open UniqueCFT.Signed (clip clip_bound clip_abs tendsto_clip)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {F : TemperedField → ℝ}

private def boundedClip (hF : Continuous F) (k : ℕ) :
    BoundedContinuousFunction TemperedField ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun φ => clip k (F φ), (by unfold clip; fun_prop)⟩ ((k : ℝ) + k) fun φ ψ => by
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (clip_bound _ _) (clip_bound _ _))

/-- Pull back the lattice and limit readings by their measure-preserving
coordinates. The isometries identify the two squared norms with the
corresponding moments, and truncations use only bounded sample convergence. -/
theorem sample_of_second_moment (w : Realization ν p a μ) (hF : Continuous F)
    (hf : ∀ n, MemLp F 2 (normalizedFieldLaw ν p (a n)).toMeasure)
    (hv : MemLp F 2 μ.toMeasure)
    (hs : Tendsto (fun n => ∫ φ, (F φ) ^ 2 ∂(normalizedFieldLaw ν p (a n)).toMeasure)
      atTop (𝓝 (∫ φ, (F φ) ^ 2 ∂μ.toMeasure))) :
    ∃ (u : ℕ → Lp ℝ 2 (law μ)) (v : Lp ℝ 2 μ.toMeasure),
      (∀ n, u n =ᵐ[law μ] fun ω => F (w.field n ω)) ∧ (v =ᵐ[μ.toMeasure] F) ∧
        Tendsto u atTop (𝓝 (bulkMap μ v)) := by
  let u (n : ℕ) := Lp.compMeasurePreservingₗᵢ ℝ (w.field n) (w.field_preserving n) ((hf n).toLp F)
  let v := hv.toLp F
  have hu (n : ℕ) : u n =ᵐ[law μ] fun ω => F (w.field n ω) :=
    (Lp.coeFn_compMeasurePreserving _ (w.field_preserving n)).trans
      ((w.field_preserving n).quasiMeasurePreserving.ae_eq_comp (hf n).coeFn_toLp)
  have hv' : bulkMap μ v =ᵐ[law μ] fun ω => F ω.1 :=
    (Lp.coeFn_compMeasurePreserving v (limit_law μ)).trans
      ((limit_law μ).quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp)
  refine ⟨u, v, hu, hv.coeFn_toLp, tendsto_of_clips ?_ ?_⟩
  · rw [LinearIsometry.norm_map, norm_sq_eq hv.coeFn_toLp]
    refine hs.congr fun n => ?_
    unfold u
    rw [LinearIsometry.norm_map, norm_sq_eq (hf n).coeFn_toLp]
  · intro k
    let g := boundedClip hF k
    let b := BoundedContinuousFunction.toLp 2 μ.toMeasure ℝ g
    have hb : b =ᵐ[μ.toMeasure] ⇑g := BoundedContinuousFunction.coeFn_toLp 2 μ.toMeasure ℝ g
    refine ⟨fun n => boundedSample (law μ) (w.measurable_field n) g,
      bulkMap μ b, ?_, ?_, w.sample_limit g hb⟩
    · intro n
      filter_upwards [boundedSample_ae (P := law μ) (w.measurable_field n) g, hu n]
        with ω hω he
      rw [hω, he]
      rfl
    · have hb' : bulkMap μ b =ᵐ[law μ] g ∘ Prod.fst :=
        (Lp.coeFn_compMeasurePreserving b (limit_law μ)).trans
          ((limit_law μ).quasiMeasurePreserving.ae_eq_comp hb)
      filter_upwards [hb', hv'] with ω hω he
      rw [hω, he]
      rfl

end StressTensor.IsingIII.WardCharge.Observable
end
