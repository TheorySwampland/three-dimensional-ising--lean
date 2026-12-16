module

public import UniqueCFT.Conformal.Deformation.PathBounds
public import UniqueCFT.Conformal.Deformation.PathStage
public import UniqueCFT.Conformal.Deformation.PhysicalInput
public import UniqueCFT.Conformal.Deformation.StageBoundGrid
public import UniqueCFT.Conformal.Deformation.InputStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two kinds of global path. A deterministic visible mask of the
reference input and the unmasked final input both use the same sequence
of intermediate signals, and the same constants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {K : CorrelationKernel} (e : G.Report) (q : PathParameter ν K s.δ)

private theorem index_lt {k i t : ℕ} (hi : i ≤ G.K) (ht : t < G.fullSize k i) :
    patchOffset (G.fullSize k) i + t < patchOffset (G.fullSize k) (G.K + 1) := by
  refine lt_of_lt_of_le ?_ (patchOffset_mono _ (Nat.succ_le_succ hi))
  rw [patchOffset, patchOffset, Finset.sum_range_succ]
  exact Nat.add_lt_add_left ht _

theorem width_ratio (N k i : ℕ) (hn : 0 < N) (hk : 0 < k) :
    Tiling.width (k * N) i / Tiling.width N i = 1 / (k : ℝ) := by
  unfold Tiling.width
  rw [Nat.cast_mul]
  field_simp

set_option maxHeartbeats 800000 in
/-- Only the sites of the input vary between a reference and a shifted
comparison. The support, smallness and dose estimates are common. -/
theorem fullStep_of_input
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 1) (hδ : 0 < s.δ) (hδ' : s.δ < 1)
    (hl : s.N * s.L * s.h < refinementThreshold q.k)
    (b c : Fin 3) (i : ℕ) (hi : i ≤ G.K) (t : ℕ) (ht : t < G.fullSize q.k i)
    (a : Point 2)
    (ha : ‖a‖ ≤ max ‖timeParameter (signedStep s.h b)‖ ‖timeParameter (signedStep s.h c)‖)
    (S : Set Space) (hS : MeasurableSet S)
    (A : ∀ n, ↥(G.sites n) → (e.family n).span)
    (hA : ∀ n y, ⇑(A n y).val =ᵐ[volume]
      patchProfile ν p Δ (G.sampler n) (S.indicator G.dose) 0 a a 0 y.val)
    (hcover : ∀ n, ∀ x ∈ Set.univ, S.indicator G.dose x ≠ 0 →
      (G.sampler n).site (patchMap 0 a a 0 x) ∈ G.sites n) :
    e.FullStep q.eight hl (fun n => Signal.linear (A n) value) b c i t q.cost
      (QuantumFieldTheory.radius (timeParameter (signedStep s.h c) -
        timeParameter (signedStep s.h b))) := by
  have hb := timeParameter_bound s b
  have hc := timeParameter_bound s c
  have ha' := ha.trans (max_le hb hc)
  obtain ⟨z, hz, rfl, hstep⟩ := G.fullStage_step q.eight hl hb hc hi ht
  let m := patchOffset (G.fullSize q.k) z.1 + t
  let X := G.fullPath q.eight hl b c
  have hlt : m < X.count := index_lt hi ht
  have hu := G.fullStage_bound q.large hl hb hc hlo (by linarith) hz m
  have hu' := (hu.with_regular (G.fullStage_const q.eight hl ha')).indicator S
  have hQ : 3 * patchRadius z.1 ≤ 3 * s.L := by linarith only [G.layer_le hi]
  have hw := width_ratio G.N q.k z.1 G.N_pos q.k_pos
  have hr := (div_le_one (width_pos G.N_pos z.1)).mp
    (hw.le.trans (one_div_le_one_div_of_le zero_lt_one
      (show (1 : ℝ) ≤ q.k by exact_mod_cast q.k_pos) |>.trans_eq one_div_one))
  have hd : DoseBound (Tiling.width G.N z.1) Δ G.dose (Tiling.width (q.k * G.N) z.1)
      (patchCenter (q.k * G.N) z) :=
    global_doseBound G.N_pos q.eight hlo (by linarith) hz
  have hcost := G.fullStage_cost q.eight z.1 (timeParameter (signedStep s.h b))
    (timeParameter (signedStep s.h c))
  rw [radius_sub_comm] at hcost
  have hn := s.N_pos
  have hpos := zero_lt_one.trans_le (patchRadius_ge_one z.1)
  refine X.step_of_stage (G := G) e.family q hlt A hs hK (by linarith) hhi hδ hδ'
    hstep (hstep.input_step ha) hQ hr hw hu hu' MeasurableSet.univ
    Measure.restrict_univ.symm G.compactDose.measurable (G.compactDose.measurable.indicator hS)
    (hd.indicator Set.univ) ((hd.indicator S).indicator Set.univ)
    (fun _ _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl) hA ?_ ?_ hcover hcost ?_
  · exact fun n _ _ hx => G.fullStage_covers q.eight hl hb hc m n hx
  · exact fun n _ _ hx => G.fullStage_covers q.eight hl hb hc (m + 1) n hx
  · exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- All deterministic masks on the physical reference input. -/
theorem fullStep (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 1) (hδ : 0 < s.δ) (hδ' : s.δ < 1)
    (hl : s.N * s.L * s.h < refinementThreshold q.k)
    (S : Finset G.CellIndex) (a b : Fin 3) (i : ℕ) (hi : i ≤ G.K)
    (t : ℕ) (ht : t < G.fullSize q.k i) :
    e.FullStep q.eight hl (fun n => (e.stable n S).signal (e.signal n 0)) a b i t q.cost
      (QuantumFieldTheory.radius (timeParameter (signedStep s.h b) -
        timeParameter (signedStep s.h a))) := by
  have h := e.fullStep_of_input q hs hK hlo hhi hδ hδ' hl a b i hi t ht 0
    (by rw [norm_zero]; exact (norm_nonneg _).trans (le_max_left _ _))
    ((gridMask G.N G.M G.K).region S) (measurableSet_gridMask_region G.M S)
    (e.fullInput S) (e.fullInput_ae S) (G.fullInput_covers S)
  simpa only [e.fullInput_linear S] using h

/-- The same patch series under its unmasked final law. -/
theorem shiftStep (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 1) (hδ : 0 < s.δ) (hδ' : s.δ < 1)
    (hl : s.N * s.L * s.h < refinementThreshold q.k)
    (b : Fin 3) (hb : b ≠ 0) (i : ℕ) (hi : i ≤ G.K)
    (t : ℕ) (ht : t < G.fullSize q.k i) :
    e.FullStep q.eight hl (fun n => e.signal n b) 0 b i t q.cost s.h := by
  have h := e.fullStep_of_input q hs hK hlo hhi hδ hδ' hl 0 b i hi t ht
    (timeParameter (signedStep s.h b)) (le_max_right _ _) Set.univ MeasurableSet.univ
    (fun n => e.site n b) (by simpa only [Set.indicator_univ] using e.shiftInput_ae b)
    (by simpa only [Set.indicator_univ] using G.shiftInput_covers b)
  have hr : QuantumFieldTheory.radius (timeParameter (signedStep s.h b) -
      timeParameter (signedStep s.h 0)) = s.h := by
    rw [show timeParameter (signedStep s.h 0) = 0 from zero_smul ℝ _, sub_zero]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) s.hh.le).mp
      ((radius_sq _).trans ((timeParameter_sq _).trans ?_))
    fin_cases b <;> simp [signedStep] at hb ⊢
  rw [hr] at h
  exact h

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
