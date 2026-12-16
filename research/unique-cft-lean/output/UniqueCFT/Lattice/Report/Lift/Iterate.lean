module

public import UniqueCFT.Lattice.Report.Lift.WithinLimit
import Mathlib.Tactic.Linarith

/-! Fixed continuum kernels for an actual calibrated step. The common
interior radius applies after the first step. The contraction is used
on every pair of iterates and once more against their limiting kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D Coupling Radial
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Δ : ℝ} {good : ℕ → Prop}

theorem eligible_rule (P : Protocol ν p) (i : P.menu.I) (μ : FieldLaw) :
    Eligible P i μ (P.menu.rule i).sensor.read := by
  let F := P.menu.rule i
  refine ⟨?_,fun X b => (show 3/4*P.menu.floor ≤ P.menu.floor by
    linarith only [P.menu.pos]).trans (F.sensor_regular.lower X b),F.sensor_flip,?_⟩
  · intro b
    let _ : MeasurableSpace TemperedField := localField (Metric.ball 0 (P.menu.radius i))
    exact (F.regular b).continuous.measurable.comp (Measurable.of_eval fun j =>
      measurable_eval (F.interior j).1 (F.interior j).2)
  simpa only [Law.distance,sub_self,abs_zero,Finset.sum_const_zero,integral_zero] using P.menu.room

theorem eligible_limit {F : ℕ → Sensor P.menu.A} {K : Kernel P.menu.A}
    (ht : ∀ᵐ X ∂μ.toMeasure, ∀ b, Tendsto (fun j => ((F j).read X).mass b) atTop
      (𝓝 ((K X).mass b)))
    (hs : Local K (P.menu.radius i)) (hl : Floor K P.menu.floor) (hf : Parity K P.menu.flip)
    (he : ∀ j, (∫ X, ((F j).read X).distance ((P.menu.rule i).sensor.read X)
      ∂μ.toMeasure) ≤ P.menu.slack/2) :
    Eligible P i μ K := by
  refine ⟨hs,fun X b => (show 3/4*P.menu.floor ≤ P.menu.floor by
    linarith only [P.menu.pos]).trans (hl X b),hf,?_⟩
  let G := (P.menu.rule i).sensor
  have hv : Tendsto (fun j => ∫ X, ((F j).read X).distance (G.read X) ∂μ.toMeasure)
      atTop (𝓝 (∫ X, (K X).distance (G.read X) ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun j => (sensor_distance (F j) G).aestronglyMeasurable) (integrable_const 2)
      (fun j => .of_forall fun X => ?_) ?_
    · rw [Real.norm_eq_abs]; exact distance_bound _ _
    filter_upwards [ht] with X hx
    exact tendsto_finsetSum _ fun b _ => ((hx b).sub_const _).abs
  exact (le_of_tendsto hv (.of_forall he)).trans_lt (half_lt_self P.menu.room)

namespace Sound

variable (h : Sound D μ Δ good)

include h in
theorem iterates
    (hstay : ∀ {F : Sensor P.menu.A}, Eligible P D.slot μ F.read →
      (∀ b, Continuous fun X => (step D μ Δ F.read X).mass b) ∧
      Floor (step D μ Δ F.read) P.menu.floor ∧ Parity (step D μ Δ F.read) P.menu.flip ∧
      (∫ X, (step D μ Δ F.read X).distance ((P.menu.rule D.slot).sensor.read X)
        ∂μ.toMeasure) ≤ P.menu.slack/2) :
    ∃ (F : ℕ → Sensor P.menu.A) (r : ℝ), 0 < r ∧ r < P.menu.radius D.slot ∧
      (∀ j, Eligible P D.slot μ (F j).read) ∧ (∀ j, Local (F j).read r) ∧
      (∀ j, Floor (F j).read P.menu.floor) ∧
      (∀ j, (∫ X, ((F j).read X).distance ((P.menu.rule D.slot).sensor.read X)
        ∂μ.toMeasure) ≤ P.menu.slack/2) ∧
      ∀ j, (F (j+1)).read = step D μ Δ (F j).read := by
  obtain ⟨r,hr,ht,hu⟩ := h.supported
  let X := {F : Sensor P.menu.A // Eligible P D.slot μ F.read}
  let x : X := ⟨(P.menu.rule D.slot).sensor,eligible_rule _ _ _⟩
  let U : X → X := fun F =>
    ⟨⟨step D μ Δ F.val.read,(hstay F.property).1⟩,
      (hu F.property).mono ht.le,
      fun Y b => (show 3/4*P.menu.floor ≤ P.menu.floor by
        linarith only [P.menu.pos]).trans ((hstay F.property).2.1 Y b),
      (hstay F.property).2.2.1,
      (hstay F.property).2.2.2.trans_lt (half_lt_self P.menu.room)⟩
  let z := fun j => U^[j] x
  refine ⟨fun j => (U (z j)).val,r,hr,ht,fun j => (U (z j)).property,
    fun j => hu (z j).property,fun j => (hstay (z j).property).2.1,
    fun j => (hstay (z j).property).2.2.2,?_⟩
  intro j
  have he : z (j+1) = U (z j) := Function.iterate_succ_apply' U j x
  exact congrArg (fun y => (U y).val.read) he

include h in
theorem exists_fixed_of_contract
    (hcontract : ∀ {K H : Kernel P.menu.A} {d : ℝ}, Eligible P D.slot μ K →
      Eligible P D.slot μ H → Within P μ K H d → 0 ≤ d →
      Within P μ (step D μ Δ K) (step D μ Δ H) (d/2))
    (hstay : ∀ {F : Sensor P.menu.A}, Eligible P D.slot μ F.read →
      (∀ b, Continuous fun X => (step D μ Δ F.read X).mass b) ∧
      Floor (step D μ Δ F.read) P.menu.floor ∧ Parity (step D μ Δ F.read) P.menu.flip ∧
      (∫ X, (step D μ Δ F.read X).distance ((P.menu.rule D.slot).sensor.read X)
        ∂μ.toMeasure) ≤ P.menu.slack/2) :
    ∃ K, Eligible P D.slot μ K ∧ Fixed P D.slot μ n D.positive Δ K ∧
      step D μ Δ K =ᵐ[μ.toMeasure] K := by
  obtain ⟨F,r,hr,ht,he,hs,hl,hn,hF⟩ := h.iterates hstay
  have hd (j k : ℕ) : Within P μ (F j).read (F (k+j)).read (Restart.error j) := by
    induction j with
    | zero =>
      rw [Restart.error,pow_zero,mul_one]
      exact Within.two _ _ _ _
    | succ j ih =>
      rw [← Nat.add_assoc,hF,hF (k+j),Restart.error_succ]
      exact hcontract (he j) (he (k+j)) ih (Restart.error_pos j).le
  have hb (j : ℕ) (b : P.menu.A) :
      (∫ X, |((F j).read X).mass b - ((F (j+1)).read X).mass b| ∂μ.toMeasure) ≤
        Restart.error j := by
    have h' := hd j 1
    rw [Nat.add_comm 1] at h'
    exact h'.absolute (hs _) (hs _) (Restart.error_pos j) b
  obtain ⟨K,hk,hm,hp,hv⟩ := exists_kernel_limit (P := P) (fun j => (F j).read)
    hs hl P.menu.pos (fun j => (he j).flip) hb
  have hK := eligible_limit hv (hk.mono ht.le) hm hp hn
  have hw (j : ℕ) : Within P μ (F j).read K (Restart.error j) := by
    refine Within.limit (hd j) tendsto_const_nhds (fun _ => hs _) (fun _ => hs _)
      (.of_forall fun _ _ => tendsto_const_nhds) ?_
    filter_upwards [hv] with X hx b
    exact (hx b).comp (tendsto_add_atTop_nat j)
  have hw' (j : ℕ) : Within P μ (F (j+1)).read (step D μ Δ K) (Restart.error (j+1)) := by
    rw [hF,Restart.error_succ]
    exact hcontract (he j) hK (hw j) (Restart.error_pos _).le
  obtain ⟨_,_,_,hu⟩ := h.supported
  have hzero : Within P μ K (step D μ Δ K) 0 := by
    refine Within.limit hw' (Restart.error_limit.comp (tendsto_add_atTop_nat 1))
      (fun _ => hs _) (fun _ => hu hK) ?_ (.of_forall fun _ _ => tendsto_const_nhds)
    filter_upwards [hv] with X hx b
    exact (hx b).comp (tendsto_add_atTop_nat 1)
  have hf := (hzero.equal hk (hu hK)).symm
  exact ⟨K,hK,⟨⟨r,hr,ht,hk⟩,hm,hp,h.realized hK,setting D μ K,hf⟩,hf⟩

end Sound
end UniqueCFT.Report.Lift
end
