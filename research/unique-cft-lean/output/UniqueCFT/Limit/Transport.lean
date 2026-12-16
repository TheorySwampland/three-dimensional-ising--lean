module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak convergence under varying transformations of Schwartz fields.
A convergent sequence of test operators acts jointly continuously on the
strong dual when the parameter is restricted to the sequence and its limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology
open QFTModel.Ising3D

/-- A sequence of weakly convergent probability measures may be pushed forward
by a jointly continuous family along a converging parameter. The proof uses
continuous lower envelopes on compact tails of the parameter sequence. -/
theorem tendsto_map_joint {X Y S : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace S] {P : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {u : ℕ → S} {s : S} {T : X → S → Y} (hw : Tendsto P atTop (𝓝 μ))
    (hu : Tendsto u atTop (𝓝 s)) (hT : Continuous (Function.uncurry T)) :
    Tendsto (fun j => (P j).map (fun x => T x (u j))) atTop
      (𝓝 (μ.map (fun x => T x s))) := by
  have hleft (c : S) : Continuous (fun x => T x c) :=
    hT.comp (continuous_id.prodMk continuous_const)
  let Q (j : ℕ) := ((P j).map (fun x => T x (u j))).toMeasure
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  refine BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
    (μs := Q) fun f _ => ?_
  let g (x : X) (c : S) := f (T x c)
  have hg : Continuous (Function.uncurry g) := f.continuous.comp hT
  have hgr (x : X) : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
  let K (n : ℕ) := insert s (Set.range fun j => u (j + n))
  have hK (n : ℕ) : IsCompact (K n) := (hu.comp (tendsto_add_atTop_nat n)).isCompact_insert_range
  choose t ht he using fun n x =>
    (hK n).exists_sInf_image_eq (Set.insert_nonempty _ _) (hgr x).continuousOn
  have hb (n x) : ‖sInf (g x '' K n)‖ ≤ ‖f‖ := by
    rw [he n x]
    exact f.norm_coe_le_norm _
  let b (n : ℕ) : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => sInf (g x '' K n)) ((hK n).continuous_sInf hg) ‖f‖ (hb n)
  have htend (x : X) : Tendsto (fun n => b n x) atTop (𝓝 (g x s)) := by
    have htx : Tendsto (fun n => t n x) atTop (𝓝 s) := by
      refine tendsto_def.mpr fun U hU => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually_mem hU)
      filter_upwards [eventually_ge_atTop N] with n hn
      change t n x ∈ U
      rcases ht n x with h | ⟨j, h⟩
      · exact h.symm ▸ mem_of_mem_nhds hU
      · rw [← h]
        exact hN _ (hn.trans (Nat.le_add_left _ _))
    exact ((hgr x).continuousAt.tendsto.comp htx).congr fun n => (he n x).symm
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ.toMeasure)
    (F := fun n x => b n x) (f := fun x => g x s) (fun _ => ‖f‖)
    (fun n => (b n).continuous.measurable.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall htend)
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (hleft s).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  refine le_of_tendsto' hlim fun n => ?_
  have hn := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw (b n)
  obtain ⟨C, hC⟩ := (BoundedContinuousFunction.isBounded_range_integral Q f).bddAbove
  rw [← hn.liminf_eq]
  refine liminf_le_liminf ?_ hn.isBoundedUnder_ge
    (isBoundedUnder_of ⟨C, fun j => hC (Set.mem_range_self j)⟩).isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop n] with j hj
  have hmem : u j ∈ K n := Set.mem_insert_of_mem _ ⟨j - n, congrArg u (Nat.sub_add_cancel hj)⟩
  dsimp only [Q]
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (hleft (u j)).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact integral_mono ((b n).integrable _) ((f.compContinuous
    ⟨_, hleft (u j)⟩).integrable _) fun x =>
      csInf_le ((hK n).bddBelow_image (hgr x).continuousOn) (Set.mem_image_of_mem _ hmem)

/-- Precomposition of a tempered field is jointly continuous on any bounded
set of test operators, for the topology of uniform convergence on bounded sets. -/
theorem continuous_field_comp_bounded {B : Set (RealTest →L[ℝ] RealTest)}
    (hB : Bornology.IsVonNBounded ℝ B) :
    Continuous (fun p : TemperedField × ↥B => p.1.comp p.2.val) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hsub : Tendsto (fun q : TemperedField × ↥B => q.1 - p.1) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self] using (continuous_fst.tendsto p).sub_const p.1
  have hleft : Tendsto (fun q : TemperedField × ↥B => (q.1 - p.1).comp q.2.val)
      (𝓝 p) (𝓝 0) := by
    refine ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff.mpr ?_
    rintro ⟨S, V⟩ ⟨hS, hV⟩
    have hb := ContinuousLinearMap.isVonNBounded_image2_apply hB hS
    filter_upwards [hsub.eventually (ContinuousLinearMap.eventually_nhds_zero_mapsTo hb hV)]
      with q hq
    intro x hx
    exact hq ⟨q.2.val, q.2.property, x, hx, rfl⟩
  have hright : Tendsto (fun q : TemperedField × ↥B => p.1.comp q.2.val) (𝓝 p)
      (𝓝 (p.1.comp p.2.val)) :=
    ((ContinuousLinearMap.postcomp RealTest p.1).continuous.comp
      (continuous_subtypeVal.comp continuous_snd)).tendsto _
  simpa only [ContinuousAt, ContinuousLinearMap.sub_comp, sub_add_cancel, zero_add]
    using hleft.add hright

/-- Weak convergence on the strong dual survives precomposition by a
convergent sequence of continuous linear test transformations. -/
theorem tendsto_fieldLaw_comp {P : ℕ → FieldLaw} {μ : FieldLaw}
    {L : ℕ → RealTest →L[ℝ] RealTest} {A : RealTest →L[ℝ] RealTest}
    (hw : Tendsto P atTop (𝓝 μ)) (hl : Tendsto L atTop (𝓝 A)) :
    Tendsto (fun j => (P j).map (fun ω => ω.comp (L j))) atTop
      (𝓝 (μ.map (fun ω => ω.comp A))) := by
  let B := insert A (Set.range L)
  let u (j : ℕ) : ↥B := ⟨L j, Set.mem_insert_of_mem _ (Set.mem_range_self _)⟩
  let s : ↥B := ⟨A, Set.mem_insert _ _⟩
  have hu : Tendsto u atTop (𝓝 s) :=
    tendsto_subtype_rng.mpr hl
  exact tendsto_map_joint (T := fun (ω : TemperedField) (b : ↥B) => ω.comp b.val) hw hu
    (continuous_field_comp_bounded (hl.isCompact_insert_range.isVonNBounded ℝ))

end UniqueCFT
end
