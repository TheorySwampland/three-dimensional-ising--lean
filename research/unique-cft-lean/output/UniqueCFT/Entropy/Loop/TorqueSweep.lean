module

public import UniqueCFT.Entropy.Loop.TorqueSlice
public import UniqueCFT.Entropy.Loop.ForceFrame

/-! Bounded changes of an unbounded conditioning region. The energy
increment is computed by the two-sided pressure in arrival order.
Any exhaustion gives the same value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {A B : Set ℂ} {t : ℂ → ℝ}
    {W : ℕ → Set ℂ}

def FillsPlane (W : ℕ → Set ℂ) : Prop :=
  ∀ A, Window A → ∀ᶠ n in atTop, A ⊆ W n

theorem fills_ball : FillsPlane (fun n => Metric.ball (0 : ℂ) (n : ℝ)) := by
  intro A ha
  obtain ⟨N,hN⟩ := ha.bounded.exists_norm_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop N)] with n hn z hz
  rw [Metric.mem_ball, dist_zero_right]
  exact (hN z hz).trans_lt hn

theorem cutPressure_eq (hm : SiteBound S M) {C : Set ℂ} (hc : Window C)
    (hb : MeasurableSet B) (z : ℂ) : cutPressure S C B z =
    ∫ a, read S (condition B z a) (sites (a, (rotation a).symm z) C) ∂orientation := by
  have hi {D : Set ℂ} (hd : Window D) :
      Integrable (fun a => Repair.score S D a z) orientation :=
    Integrable.of_bound ((Repair.measurable_score S hd).comp
      (measurable_id'.prodMk measurable_const)).aestronglyMeasurable M
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Repair.score_bound hm _ _ _)
  rw [cutPressure, Repair.pressure, Repair.pressure, ← integral_sub (hi (clip_window hc hb))
    (hi (clip_window hc hb.compl)), ← integral_div]
  apply integral_congr_ae
  filter_upwards with a
  have he {D : Set ℂ} (hd : MeasurableSet D) : Repair.environment (D ∩ C) a z =
      observed (condition D z a) (sites (a, (rotation a).symm z) C) := by
    ext i
    rw [Repair.mem_env (clip_window hc hd), mem_observed, mem_sites hc.bounded]
    simp only [position, map_add, LinearIsometryEquiv.apply_symm_apply, condition, mem_ofPred,
      mem_inter_iff, add_comm z]
    tauto
  rw [read,Repair.score,Repair.score,he hb,he hb.compl]
  rfl

theorem tendsto_cutPressure (hs : Submodular S) (hm : SiteBound S M)
    (hw : ∀ n, Window (W n)) (hf : FillsPlane W) (hb : MeasurableSet B) (z : ℂ) :
    Tendsto (fun n => cutPressure S (W n) B z) atTop (𝓝 (pressure S B z)) := by
  have ht (a : Circle) : Tendsto (fun n => sites (a, (rotation a).symm z) (W n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    have he : ∀ᶠ n in atTop, ∀ i ∈ K, position (a, (rotation a).symm z) i ∈ W n := by
      apply (eventually_all_finset K).mpr
      intro i _
      exact (hf _ ⟨measurableSet_singleton _, Bornology.isBounded_singleton⟩).mono
        fun _ h => h (mem_singleton _)
    exact he.mono fun n h _ hi => (mem_sites (hw n).bounded).mpr (h _ hi)
  simp_rw [cutPressure_eq hm (hw _) hb]
  unfold pressure
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · intro n
    have hq : Measurable (fun a : Circle => (a,(rotation a).symm z)) := by
      have he (a : Circle) : (rotation a).symm z = (a : ℂ)⁻¹ * z := by
        apply (rotation a).injective
        rw [LinearIsometryEquiv.apply_symm_apply, rotation_apply]
        exact (mul_inv_cancel_left₀ (Circle.coe_ne_zero a) z).symm
      simp only [he]
      exact measurable_id'.prodMk (Circle.measurable_coe.inv.mul_const _)
    apply Measurable.aestronglyMeasurable
    refine measurable_read S (fun i => ?_) ((measurable_sites (hw n)).comp hq)
    exact (measurable_const.add (Circle.measurable_coe.mul_const _)) hb
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact read_bound hm _ _
  exact Eventually.of_forall fun a => (tendsto_score hs hm _).comp (ht a)

theorem integral_sweep (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (ha : Window A) (hb : MeasurableSet B) (hd : Disjoint A B)
    (hf : Measurable t) (hu : Untied A t) (hw : ∀ n, Window (W n)) (he : FillsPlane W) :
    Tendsto (fun n => cutEntropy S (W n) (B ∪ A) - cutEntropy S (W n) B) atTop
      (𝓝 (∫ z in A, pressure S (history A B t z) z)) := by
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  have hh := measurable_history ha.measurable hb hf
  have hl : Tendsto (fun n => ∫ z in A, cutPressure S (W n) (history A B t z) z)
      atTop (𝓝 (∫ z in A, pressure S (history A B t z) z)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · exact fun n => (measurable_cutPressure S (hw n) hh).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs]; exact cutPressure_bound hm _ _ _
    exact Eventually.of_forall fun z => tendsto_cutPressure hs hm hw he
      ((measurable_const.prodMk measurable_id') hh) z
  exact hl.congr' ((he A ha).mono fun n hn => (cut_sweep hs ht hm ha hb hd hf hu (hw n) hn).symm)

end UniqueCFT.Entropy.Sweep.TwoSided
end
