module

public import UniqueCFT.Lattice.Report.AtField
public import UniqueCFT.Limit.Transport
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Linarith

/-! Joint testing of a lattice field and a convergent parameter.
Bounds apply simultaneously to every parameter, with no assumption
of a metric on the tempered-field topology. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {S : Type*} [TopologicalSpace S] {u : ℕ → S} {s : S}
    {F : TemperedField → S → ℝ} {B : ℝ}

theorem tendsto_integral_joint (hm : IsSubsequentialScalingLimit ν p a μ)
    (hu : Tendsto u atTop (𝓝 s)) (hf : Continuous (Function.uncurry F))
    (hb : ∀ X y, |F X y| ≤ B) :
    Tendsto (fun j => ∫ σ, F (normalizedMagnetization ν p (a j) σ) (u j) ∂ν.val.toMeasure)
      atTop (𝓝 (∫ X, F X s ∂μ.toMeasure)) := by
  let T := fun X y => (⟨F X y,abs_le.mp (hb X y)⟩ : Set.Icc (-B) B)
  let g : ↥(Set.Icc (-B) B) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    Subtype.val continuous_subtypeVal B (fun x => by rw [Real.norm_eq_abs]; exact abs_le.mpr x.2)
  have hT : Continuous (Function.uncurry T) := hf.subtype_mk _
  have hc (v : S) : Continuous (fun X => T X v) :=
    hT.comp (continuous_id.prodMk continuous_const)
  have he (v : S) (ρ : FieldLaw) :
      (∫ x, g x ∂(ρ.map (fun X => T X v)).toMeasure) =
      ∫ X, F X v ∂ρ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (hc v).measurable.aemeasurable
      g.continuous.measurable.aestronglyMeasurable]
    rfl
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_map_joint (T := T) hm.2 hu hT) g
  rw [← he s μ]
  apply ht.congr'
  filter_upwards with j
  rw [he]
  have hl : Continuous (normalizedMagnetization ν p (a j)) :=
    (continuous_const_smul _).comp (continuous_rawMagnetization (hm.1.1 j))
  have hd : Continuous (fun X => F X (u j)) := hf.comp (continuous_id.prodMk continuous_const)
  change (∫ X, F X (u j) ∂(normalizedFieldLaw ν p (a j)).toMeasure) = _
  rw [normalizedFieldLaw,ProbabilityMeasure.toMeasure_map,integral_map
    hl.measurable.aemeasurable hd.measurable.aestronglyMeasurable]

theorem eventually_integral_small {ε : ℝ} (ν : CriticalState) (p : NormalizationTest)
    {F : TemperedField → ℝ → ℝ} (hf : Continuous (Function.uncurry F))
    (hb : ∀ X y, |F X y| ≤ B) (hz : ∀ X, F X 0 = 0) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ σ, F (normalizedMagnetization ν p t σ) δ ∂ν.val.toMeasure) ≤ ε := by
  by_contra! h
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (j : ℕ) : ∃ t, 0 < t ∧ t < d j ∧
      ε < (∫ σ, F (normalizedMagnetization ν p t σ) (d j) ∂ν.val.toMeasure) := by
    obtain ⟨t,ht',hp,hl⟩ := ((h (d j) (hd j)).and_eventually
      ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (hd j))))).exists
    exact ⟨t,hp,hl,ht'⟩
  choose t hp hl hu using hex
  have hm : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun j => (hp j).le) (fun j => (hl j).le) ht,.of_forall hp⟩
  obtain ⟨j,ρ,hj,hρ⟩ := exists_subsequence_of_tendsto_mesh ν p t hm
  have hc := tendsto_integral_joint hρ (ht.comp hj.tendsto_atTop) hf hb
  simp only [hz,integral_zero] at hc
  obtain ⟨k,hk⟩ := (hc.eventually_le_const he).exists
  exact (hu (j k)).not_ge hk

end UniqueCFT.Report.Lift
end
