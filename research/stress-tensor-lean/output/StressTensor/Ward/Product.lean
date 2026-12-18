module

public import StressTensor.Ward.Leg

/-! Transfer of the per-leg estimates to the product of the actual spin
state and the two noises. Integrating the noise recovers exactly the
original spin product, even for coincident magnetic legs. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound noiseMean)
open StressTensor.Affine (Space)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {m s : ℕ} {D : Finset Site} {b : Site → ℝ}
    {v w : Fin m → Site → ℝ} {u : Fin m → ℝ} {C : ℝ}

theorem probes_mean (hb : ∀ x ∈ D, b x ≠ 0) (v : Fin m → Site → ℝ) :
    noiseMean (noise D) (probes D b v) = magnetic D v := by
  funext σ
  let q := fun i => detector D b (v i)
  let S := Affine.rawSignal D b σ
  have hw := polynomial_wick q Finset.univ
  have hp : MeasurePreserving Prod.fst (noise D) (stdGaussian (Space D)) :=
    measurePreserving_fst
  have hm : Measurable (fun y => polynomial q Finset.univ (y + S)) :=
    hw.cont.measurable.comp (measurable_id.add measurable_const)
  have he := integral_map (μ := noise D) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq,hw.recover] at he
  refine he.symm.trans ?_
  simp only [q, S, detector_inner D b _ hb, magnetic]

theorem probes_l2 (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (v : Fin m → Site → ℝ) :
    MemLp (probes D b v) 2 (ν.val.toMeasure.prod (noise D)) :=
  (memLp_congr_ae (f := sample D b v ∘ Affine.patternPair D)
    (.of_forall fun x => sample_spin D b v x.1 x.2)).mp
      ((sample_l2 ν D b v).comp_measurePreserving (Affine.patternPair_preserving ν D))

theorem probes_bound (hs : 0 < s) (hv : ∀ i, Leg ν D s (m+1) (v i) (u i)) :
    L2Bound (ν.val.toMeasure.prod (noise D)) (probes D (Affine.strength ν s) v)
      (Real.sqrt (readoutCost m) * ∏ i, u i) := by
  let b := Affine.strength ν s
  have h₁ (x : Site) (_ : x ∈ D) : b x ≠ 0 := (Affine.strength_pos ν s hs x).ne'
  have hu : 0 ≤ ∏ i, u i := Finset.prod_nonneg fun i _ => (hv i).positive.le
  have hb := detector_bound D b h₁ v u (fun i => (hv i).positive)
    (fun i => (hv i).norm) (fun i => (hv i).level)
  have hp := (full_law ν D b).comp (Affine.patternPair_preserving ν D)
  let Q := polynomial (fun i => detector D b (v i)) Finset.univ
  have hm : Measurable (fun y => Q y^2) := (polynomial_wick _ _).cont.measurable.pow_const _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable] at hb
  refine L2Bound.of_integral_le (probes_l2 ν D b v) (by positivity) ?_
  rw [mul_pow,Real.sq_sqrt (readoutCost_nonneg _)]
  refine Eq.trans_le ?_ hb
  exact integral_congr_ae (.of_forall fun x => congrArg (· ^ 2) (sample_spin D b v x.1 x.2).symm)

theorem magnetic_bound (hb : ∀ x ∈ D, b x ≠ 0)
    (h : L2Bound (ν.val.toMeasure.prod (noise D)) (probes D b v) C) :
    L2Bound ν.val.toMeasure (magnetic D v) C := by
  have he := Affine.noiseMean_bound h
  rwa [probes_mean hb] at he

theorem magnetic_difference_bound (hb : ∀ x ∈ D, b x ≠ 0)
    (h : L2Bound (ν.val.toMeasure.prod (noise D)) (fun x => probes D b v x - probes D b w x) C) :
    L2Bound ν.val.toMeasure (fun σ => magnetic D v σ - magnetic D w σ) C := by
  refine (Affine.noiseMean_bound h).congr (.of_forall fun σ => ?_)
  rw [← probes_mean hb v, ← probes_mean hb w]
  exact integral_sub ((observed_l2 D b v σ).integrable (by norm_num))
    ((observed_l2 D b w σ).integrable (by norm_num))

theorem spin_size {F : SpinConfiguration → ℝ}
    (h : L2Bound ν.val.toMeasure F C) : UniqueCFT.Report.Response.size ν F ≤ C :=
  UniqueCFT.Observation.integral_abs_le_of_sq h.memLp h.nonneg h.integral_le

end StressTensor.Ward
end
