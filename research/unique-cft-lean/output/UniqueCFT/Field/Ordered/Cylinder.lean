module

public import UniqueCFT.Field.Ordered.Definition
public import UniqueCFT.Field.Coupling.DenseSystem
public import UniqueCFT.Field.MomentDetermination

/-! Characteristic functions of compactly supported smearings determine
a finite measure on every local field sigma-algebra. The measures may
be arbitrary finite tilts of the original field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open Set MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Coupling

variable {V : Set (Point 2)}

theorem local_projection {ι : Type} [Fintype ι] (f : ι → Cylinder.Test V)
    (L : StrongDual ℝ (ι → ℝ)) :
    ∃ g : Cylinder.Test V, ∀ ω, L (Cylinder.read f ω) = ω g.val := by
  classical
  let A (i : ι) := L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  let g : RealTest := ∑ i, A i 1 • (f i).val
  let K := ⋃ i, tsupport (⇑(f i).val)
  have hc : IsCompact K := isCompact_iUnion fun i => (f i).property.1
  have hs : tsupport (⇑g) ⊆ K := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra hn
    apply hx
    unfold g
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hz : (f i).val x = 0 := by
      by_contra hne
      exact hn (mem_iUnion.mpr ⟨i, subset_tsupport _ hne⟩)
    simp [hz]
  refine ⟨⟨g, hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (iUnion_subset fun i => (f i).property.2)⟩, fun ω => ?_⟩
  change L (Cylinder.read f ω) = ω (∑ i, A i 1 • (f i).val)
  rw [← L.sum_comp_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change A i (ω (f i).val) = ω (A i 1 • (f i).val)
  rw [map_smul, smul_eq_mul, mul_comm]
  simpa only [smul_eq_mul, mul_one] using (A i).map_smul (ω (f i).val) 1

variable {ρ τ : Measure TemperedField} [IsFiniteMeasure ρ] [IsFiniteMeasure τ]

theorem local_map_eq_of_moments
    (hr : ∀ f : Cylinder.Test V, Integrable (fun ω : TemperedField =>
      Real.exp |ω f.val|) ρ)
    (ht : ∀ f : Cylinder.Test V, Integrable (fun ω : TemperedField =>
      Real.exp |ω f.val|) τ)
    (he : ∀ (f : Cylinder.Test V) (n : ℕ),
      (∫ ω, (ω f.val) ^ n ∂ρ) = ∫ ω, (ω f.val) ^ n ∂τ)
    {ι : Type} [Fintype ι] (f : ι → Cylinder.Test V) :
    ρ.map (Cylinder.read f) = τ.map (Cylinder.read f) := by
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨g, hg⟩ := local_projection f L
  have hg' : L ∘ Cylinder.read f = fun ω => ω g.val := funext hg
  have hgm : Measurable (fun ω : TemperedField => ω g.val) :=
    (continuous_eval_const _).measurable
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (Cylinder.read_measurable f),
    Measure.map_map L.continuous.measurable (Cylinder.read_measurable f), hg',
    charFun_apply_real, charFun_apply_real]
  simp only [one_mul, Complex.ofReal_one]
  have hm : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
      (ρ.map (fun ω => ω g.val)) := by fun_prop
  rw [integral_map hgm.aemeasurable hm,
    integral_map hgm.aemeasurable (by fun_prop)]
  apply (hasSum_characteristic_of_integrable_exp_abs hgm (hr g)).unique
  exact (hasSum_characteristic_of_integrable_exp_abs hgm (ht g)).congr_fun
    (fun n => by rw [he g n])

theorem local_eq_of_moments
    (hr : ∀ f : Cylinder.Test V, Integrable (fun ω : TemperedField =>
      Real.exp |ω f.val|) ρ)
    (ht : ∀ f : Cylinder.Test V, Integrable (fun ω : TemperedField =>
      Real.exp |ω f.val|) τ)
    (he : ∀ (f : Cylinder.Test V) (n : ℕ),
      (∫ ω, (ω f.val) ^ n ∂ρ) = ∫ ω, (ω f.val) ^ n ∂τ)
    (s : Set TemperedField) (hs : MeasurableSet[localField V] s) : ρ s = τ s := by
  have hb (t : Set TemperedField) (ht' : t ∈ Cylinder.events V) : ρ t = τ t := by
    obtain ⟨ι, hi, f, A, ha, rfl⟩ := ht'
    let : Fintype ι := Fintype.ofFinite _
    rw [← Measure.map_apply (Cylinder.read_measurable f) ha,
      local_map_eq_of_moments hr ht he, Measure.map_apply (Cylinder.read_measurable f) ha]
  have hu := hb _ (Cylinder.univ_mem V)
  induction s, hs using MeasurableSpace.induction_on_inter (Cylinder.generate_events V).symm
      (Cylinder.isPiSystem_events V) with
  | empty => simp
  | basic t h => exact hb t h
  | compl t h ih =>
    rw [measure_compl (localField_le _ _ h) (measure_ne_top ρ _),
      measure_compl (localField_le _ _ h) (measure_ne_top τ _), ih, hu]
  | iUnion t hd hm ih =>
    rw [measure_iUnion hd (fun i => localField_le _ _ (hm i)),
      measure_iUnion hd (fun i => localField_le _ _ (hm i))]
    exact tsum_congr ih

end UniqueCFT.OrderedTest
end
