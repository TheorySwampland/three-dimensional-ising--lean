module

public import UniqueCFT.Lattice.Report.Response.Orbit.Local
public import UniqueCFT.Limit.Orbit
import IsingI.Compose
import IsingI.LawUnique

/-! Enlarging the observation region uses an integer number of extra
block steps. The same dilation brings both the desired test and the
normalization test inside the unit cell. The transported marginal
is consequently determined without assuming scale covariance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {r R t : ℝ} {f : RealTest} {μ η : FieldLaw} {i j : ℕ → ℕ}

theorem mesh_add (s n k l : ℕ) :
    mesh s n (k+l) = ((n:ℝ)^l)⁻¹ * mesh s n k := by
  rw [mesh,scale_add,Nat.cast_mul,Nat.cast_pow,mul_inv,mul_comm,mesh]

namespace Orbit

theorem eventually_inside (hn : 1 < n) (hf : HasCompactSupport ⇑f) :
    ∀ᶠ l : ℕ in atTop, tsupport ⇑(dilateTest ((n:ℝ)^l)
      (pow_pos (Nat.cast_pos.mpr (zero_lt_one.trans hn)) l) f) ⊆ Metric.closedBall 0 (1/4) := by
  obtain ⟨R,hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  have ht : Tendsto (fun l : ℕ => (n:ℝ)^l * (1/4:ℝ)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.mpr hn)).atTop_mul_const (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop R)] with l hl
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  change f ((n:ℝ)^l • x) ≠ 0 at hx
  have hu := hR (subset_tsupport _ hx)
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^l)] at hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_mul_le_mul_left (hu.trans hl) (by positivity)

theorem transport_marginal (ht : 0 < t) (p : NormalizationTest) (μ : FieldLaw)
    (f : RealTest) :
    (transportLaw p μ t ht).toMeasure.map (fun ω => ω f) =
      let v := Real.sqrt (∫ x : ℝ, x^2 ∂μ.toMeasure.map (fun ω => ω (dilateTest t ht p.test)))
      (μ.toMeasure.map (fun ω => ω (dilateTest t ht f))).map (fun x => v⁻¹ * x) := by
  have hq : Measurable (fun ω : TemperedField => ω (dilateTest t ht p.test)) :=
    (continuous_eval_const _).measurable
  have hf : Measurable (fun ω : TemperedField => ω (dilateTest t ht f)) :=
    (continuous_eval_const _).measurable
  have hi : Measurable (fun x : ℝ => x^2) := by fun_prop
  simp only [transportLaw,ProbabilityMeasure.toMeasure_map,
    integral_map hq.aemeasurable hi.aestronglyMeasurable]
  rw [Measure.map_map (continuous_const_smul _).measurable
    (IsingI.continuous_comp_right _).measurable,
    Measure.map_map (continuous_eval_const f).measurable
      ((continuous_const_smul _).comp (IsingI.continuous_comp_right _)).measurable,
    Measure.map_map (show Measurable (fun x : ℝ => (Real.sqrt (∫ ω : TemperedField,
      (ω (dilateTest t ht p.test))^2 ∂μ.toMeasure))⁻¹ * x) by fun_prop) hf]
  rfl

theorem shift_tangent (hn : 1 < n) (hi : Tendsto i atTop atTop)
    (hμ : IsSubsequentialScalingLimit ν p (mesh s n ∘ i) μ) (l : ℕ) :
    ∃ θ : FieldLaw, Tendsto (fun a => i a + l) atTop atTop ∧
      IsSubsequentialScalingLimit ν p (mesh s n ∘ (fun a => i a + l)) θ ∧
      transportLaw p θ ((n:ℝ)^l) (pow_pos (Nat.cast_pos.mpr (zero_lt_one.trans hn)) l) = μ := by
  have ht : 0 < (n:ℝ)^l := by positivity
  let θ := transportLaw p μ _ (inv_pos.mpr ht)
  have hθ : IsSubsequentialScalingLimit ν p (mesh s n ∘ (fun a => i a + l)) θ := by
    simpa only [Function.comp_def,mesh_add,θ] using transport_const hμ (inv_pos.mpr ht)
  refine ⟨θ,(tendsto_add_atTop_nat l).comp hi,hθ,?_⟩
  have hu := (transport_const hθ ht).2
  simp only [Function.comp_def,mesh_add,mul_inv_cancel_left₀ ht.ne'] at hu
  exact IsingI.law_limit_unique hu hμ.2

variable {O : Orbit P s n}

theorem Converges.unique (h : O.Converges) (hn : 1 < n)
    (hR : R < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 R)
    (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop)
    (hμ : IsSubsequentialScalingLimit ν p (mesh s n ∘ i) μ)
    (hη : IsSubsequentialScalingLimit ν p (mesh s n ∘ j) η) : μ = η := by
  apply field_law_ext_of_compact_characteristic
  intro f hf
  have hp' : HasCompactSupport ⇑p.test :=
    (isCompact_closedBall (0 : Point 2) R).of_isClosed_subset (isClosed_tsupport _) hp
  obtain ⟨l,hl,hq⟩ := ((eventually_inside hn hf).and (eventually_inside hn hp')).exists
  obtain ⟨θ,hi',hθ,eθ⟩ := shift_tangent hn hi hμ l
  obtain ⟨ζ,hj',hζ,eζ⟩ := shift_tangent hn hj hη l
  have he := h.local_marginal hn hR hp hi' hj' hθ hζ (by norm_num : (1:ℝ)/4 < 1/2) hl
  have hd := h.local_marginal hn hR hp hi' hj' hθ hζ (by norm_num : (1:ℝ)/4 < 1/2) hq
  rw [← eθ,← eζ,fieldCharacteristic_eq_charFun,fieldCharacteristic_eq_charFun,
    transport_marginal,transport_marginal,he,hd]

end Orbit
end UniqueCFT.Report
end
