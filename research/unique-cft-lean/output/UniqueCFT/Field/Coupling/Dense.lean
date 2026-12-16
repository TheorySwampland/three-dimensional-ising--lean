module

public import UniqueCFT.Field.Coupling.DenseSpan
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Local cylinder density

Under any finite field law, bounded continuous functions of finitely many
compactly supported local tests are dense in the corresponding local L² space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Set MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped ENNReal RealInnerProductSpace

namespace Cylinder

variable {V : Set (Point 2)} {μ : Measure TemperedField} [IsFiniteMeasure μ]

/-- A vector orthogonal to cylinder functions integrates to zero on local events. -/
theorem integral_eq_zero {g : Lp ℝ 2 μ} (hg : g ∈ (functions V μ)ᗮ)
    (s : Set TemperedField) (hs : MeasurableSet[localField V] s) :
    ∫ ω in s, g ω ∂μ = 0 := by
  have h (t : Set TemperedField) (ht : t ∈ events V) : ∫ ω in t, g ω ∂μ = 0 := by
    have hm : MeasurableSet t := by
      obtain ⟨ι, _, f, A, ha, rfl⟩ := ht
      exact (read_measurable f) ha
    rw [← L2.inner_indicatorConstLp_one hm (measure_ne_top μ t)]
    have hg' : g ∈ (functions V μ).topologicalClosureᗮ := by
      rwa [Submodule.orthogonal_closure]
    exact (Submodule.mem_orthogonal _ _).mp hg' _ (indicator_mem ht hm)
  have h0 : ∫ ω, g ω ∂μ = 0 := by simpa using h _ (univ_mem V)
  have hi := (Lp.memLp g).integrable (by norm_num)
  induction s, hs using MeasurableSpace.induction_on_inter (generate_events V).symm
      (isPiSystem_events V) with
  | empty => simp
  | basic t ht => exact h t ht
  | compl t ht ih =>
    have hsum := integral_add_compl (localField_le V t ht) hi
    rwa [ih, zero_add, h0] at hsum
  | iUnion t hd ht ih =>
    rw [integral_iUnion (fun i => localField_le V _ (ht i)) hd hi.integrableOn]
    simp [ih]

theorem total (V : Set (Point 2)) (μ : Measure TemperedField) [IsFiniteMeasure μ] :
    lpMeas ℝ ℝ (localField V) 2 μ ≤ (functions V μ).topologicalClosure := by
  intro b hb
  refine Lp.induction_stronglyMeasurable (localField_le V) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun v => v ∈ (functions V μ).topologicalClosure) ?_ ?_ ?_ b
    (mem_lpMeas_iff_aestronglyMeasurable.mp hb)
  · intro c s hs hμ
    change indicatorConstLp 2 (localField_le V s hs) hμ.ne c ∈
      (functions V μ).topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro g hg
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ, integral_eq_zero hg s hs,
      inner_zero_right]
  · intro g h hg hh _ _ _ hu hv
    exact Submodule.add_mem _ hu hv
  · exact (Submodule.isClosed_topologicalClosure _).preimage continuous_subtypeVal

end Cylinder

/-- Approximate a local L² observable by a bounded continuous finite cylinder,
retaining the prescribed support of every test. -/
theorem exists_cylinder (V : Set (Point 2)) {μ : FieldLaw} {b : Lp ℝ 2 μ.toMeasure}
    (hb : b ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (f : Fin n → RealTest) (G : (Fin n → ℝ) → ℝ) (C : ℝ),
      (∀ i, HasCompactSupport (⇑(f i)) ∧ tsupport (⇑(f i)) ⊆ V) ∧
      Continuous G ∧ (∀ y, |G y| ≤ C) ∧ ∃ v : Lp ℝ 2 μ.toMeasure,
        v =ᵐ[μ.toMeasure] (fun ω => G (fun i => ω (f i))) ∧ dist b v ≤ ε := by
  classical
  have h : b ∈ closure (Cylinder.functions V μ.toMeasure : Set (Lp ℝ 2 μ.toMeasure)) :=
    Cylinder.total V μ.toMeasure hb
  obtain ⟨v, hv, hvε⟩ := Metric.mem_closure_iff.mp h ε hε
  obtain ⟨ι, hi, f, G, C, hG, hC, hv'⟩ := hv
  let : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let T (x : Fin (Fintype.card ι) → ℝ) (i : ι) := x (e i)
  refine ⟨Fintype.card ι, fun i => (f (e.symm i)).val, G ∘ T, C,
    fun i => (f (e.symm i)).property, hG.comp (continuous_pi fun _ => continuous_apply _),
    fun x => hC _, v, hv'.trans ?_, hvε.le⟩
  exact Filter.Eventually.of_forall fun ω => by
    simp only [Function.comp_apply, T, e.symm_apply_apply]
    rfl

end UniqueCFT.Coupling

end
