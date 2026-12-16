module

public import UniqueCFT.Field.Coupling.DenseSystem
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Bounded continuous cylinder functions and their closed linear span. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Cylinder

open BoundedContinuousFunction Set MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped ENNReal

/-- Bounded continuous functions of finitely many compactly supported measurements. -/
def functions (V : Set (Point 2)) (μ : Measure TemperedField) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {v | ∃ (ι : Type), Finite ι ∧
    ∃ (f : ι → Test V) (G : (ι → ℝ) → ℝ) (C : ℝ),
      Continuous G ∧ (∀ x, |G x| ≤ C) ∧ v =ᵐ[μ] fun ω => G (read f ω)}
  zero_mem' := ⟨Empty, inferInstance, Empty.elim, fun _ => 0, 0,
    continuous_const, fun _ => le_of_eq (abs_zero), Lp.coeFn_zero ℝ 2 μ⟩
  add_mem' := by
    rintro v w ⟨ι, hi, f, G, C, hG, hC, hv⟩ ⟨κ, hk, g, H, D, hH, hD, hw⟩
    let L (x : (ι ⊕ κ) → ℝ) (i : ι) := x (.inl i)
    let R (x : (ι ⊕ κ) → ℝ) (j : κ) := x (.inr j)
    have hL : Continuous L := continuous_pi fun _ => continuous_apply _
    have hR : Continuous R := continuous_pi fun _ => continuous_apply _
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim f g, fun x => G (L x) + H (R x), C + D,
      (hG.comp hL).add (hH.comp hR), fun x =>
        (abs_add_le _ _).trans (add_le_add (hC _) (hD _)), ?_⟩
    exact (Lp.coeFn_add v w).trans (hv.add hw)
  smul_mem' := by
    rintro c v ⟨ι, hi, f, G, C, hG, hC, hv⟩
    refine ⟨ι, hi, f, fun x => c * G x, |c| * C, continuous_const.mul hG, ?_, ?_⟩
    · intro x
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
    · filter_upwards [Lp.coeFn_smul c v, hv] with ω he hv'
      rw [he, Pi.smul_apply, smul_eq_mul, hv']

variable {V : Set (Point 2)} {μ : Measure TemperedField} [IsFiniteMeasure μ]

/-- Every square-integrable function of a finite measurement lies in the closure. -/
theorem comp_mem {ι : Type} [Finite ι] (f : ι → Test V)
    (h : MeasurePreserving (read f) μ (μ.map (read f))) (g : Lp ℝ 2 (μ.map (read f))) :
    Lp.compMeasurePreservingₗᵢ ℝ (read f) h g ∈ (functions V μ).topologicalClosure := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let ν := μ.map (read f)
  let L : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ (read f) h
  have hd : DenseRange (BoundedContinuousFunction.toLp 2 ν ℝ :
      ((ι → ℝ) →ᵇ ℝ) →L[ℝ] Lp ℝ 2 ν) :=
    BoundedContinuousFunction.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)
  refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure
    (functions V μ)).preimage L.continuous) (hd g)
  rintro _ ⟨G, rfl⟩
  apply (functions V μ).le_topologicalClosure
  refine ⟨ι, inferInstance, f, G, ‖G‖, G.continuous, ?_, ?_⟩
  · intro x
    exact (Real.norm_eq_abs _).symm.le.trans (G.norm_coe_le_norm x)
  · exact (Lp.coeFn_compMeasurePreserving _ h).trans
      (h.quasiMeasurePreserving.ae_eq_comp (BoundedContinuousFunction.coeFn_toLp 2 ν ℝ G))

/-- In particular every finite cylinder event has its indicator in the closure. -/
theorem indicator_mem {s : Set TemperedField} (hs : s ∈ events V) (hm : MeasurableSet s) :
    indicatorConstLp 2 hm (measure_ne_top μ s) (1 : ℝ) ∈
      (functions V μ).topologicalClosure := by
  obtain ⟨ι, hi, f, A, ha, rfl⟩ := hs
  let h : MeasurePreserving (read f) μ (μ.map (read f)) := ⟨read_measurable f, rfl⟩
  let g := indicatorConstLp 2 ha (measure_ne_top (μ.map (read f)) A) (1 : ℝ)
  suffices indicatorConstLp 2 hm (measure_ne_top μ _) (1 : ℝ) =
      Lp.compMeasurePreservingₗᵢ ℝ (read f) h g by
    rw [this]
    exact comp_mem f h g
  apply Lp.ext
  refine indicatorConstLp_coeFn.trans ((Lp.coeFn_compMeasurePreserving g h).trans
    ((h.quasiMeasurePreserving.ae_eq_comp (show g =ᵐ[μ.map (read f)]
      A.indicator (fun _ => (1 : ℝ)) from indicatorConstLp_coeFn)).trans ?_)).symm
  exact Filter.Eventually.of_forall fun ω => by
    by_cases hw : read f ω ∈ A
    · have hw' : ω ∈ read f ⁻¹' A := hw
      rw [Function.comp_apply, Set.indicator_of_mem hw, Set.indicator_of_mem hw']
    · have hw' : ω ∉ read f ⁻¹' A := hw
      rw [Function.comp_apply, Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']

end UniqueCFT.Coupling.Cylinder

end
