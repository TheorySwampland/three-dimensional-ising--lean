module

public import UniqueCFT.Lattice.FiniteArm.Growth
public import UniqueCFT.Selection.FiniteArm.Representative
public import UniqueCFT.Entropy.Inner.Saturation.Measurable

/-!
# Measurable arm representatives on an actual spatial net

A countable family of interior probes controls each pair of fixed
relative lengths. At regular radii concavity gives continuity only
at positive length, which is enough for joint measurability.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.FiniteArm Sweep Inner.Saturation
open scoped ENNReal Topology

private theorem measurable_positive {f : ℝ → ℝ → ℝ}
    (hm : ∀ u, 0 < u → Measurable (f u))
    (hc : ∀ s, ContinuousOn (fun u => f u s) (Ioi 0))
    (hz : ∀ u, u ≤ 0 → ∀ s, f u s = 0) :
    Measurable (Function.uncurry f) := by
  let G (n : ℕ) (u s : ℝ) := f (max (dyadic n) u) s
  have hG (n) : Measurable (Function.uncurry (G n)) :=
    measurable_uncurry_of_continuous_of_measurable (fun s =>
      (hc s).comp_continuous (continuous_const.max continuous_id)
        (fun _ => (dyadic_pos n).trans_le (le_max_left _ _)))
      (fun _ => hm _ ((dyadic_pos n).trans_le (le_max_left _ _)))
  let U := {z : ℝ × ℝ | 0 < z.1}
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_fst
  apply measurable_of_tendsto_metrizable (fun n => (hG n).indicator hU)
  refine tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr' ?_
  by_cases hu : 0 < z.1
  · filter_upwards [dyadic_tendsto.eventually_le_const hu] with n hn
    rw [indicator_of_mem (show z ∈ U from hu)]
    simp only [Function.uncurry,G,max_eq_right hn]
  · filter_upwards with n
    rw [indicator_of_notMem (show z ∉ U from hu)]
    exact hz _ (le_of_not_gt hu) _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {E : Set ℝ}

private theorem measurable_on_good (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (he : MeasurableSet E) (hc : ∀ s ∈ E, CircleCover M (exp s))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Measurable (E.indicator fun s => netContact Ω M (exp s) (b*exp s) (a*exp s)) := by
  let F (r : ℝ) := ⨆ i : ProbeIndex, ⨆ j : ProbeIndex,
    probeCharge Ω M a b (probeBase i) (probeBase j) r
  have hf : Measurable F := Measurable.iSup fun i => Measurable.iSup fun j =>
    measurable_probeCharge hΩ hm ha.le hb.le (isOpen_probeBase i) (isOpen_probeBase j)
  have heq : (E.indicator fun s => netContact Ω M (exp s) (b*exp s) (a*exp s)) =
      E.indicator (fun s => (F (exp s)).toReal) := by
    funext s
    by_cases hs : s ∈ E
    · rw [indicator_of_mem hs,indicator_of_mem hs,
        netContact_eq _ _ _ (mul_pos hb (exp_pos _)) (mul_pos ha (exp_pos _)),
        cutContact_iSup hΩ hm (hc s hs) (exp_pos s) ha hb]
    · rw [indicator_of_notMem hs,indicator_of_notMem hs]
  rw [heq]
  exact (hf.comp continuous_exp.measurable).ennreal_toReal.indicator he

private theorem measurable_limit_on_good (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (he : MeasurableSet E) (hc : ∀ s ∈ E, CircleCover M (exp s))
    (hd : ∀ s ∈ E, Law (netContact Ω M (exp s))) {b : ℝ} (hb : 0 < b) :
    Measurable (E.indicator fun s => netArm Ω M (exp s) (b*exp s)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply measurable_of_tendsto_metrizable (fun n : ℕ =>
    measurable_on_good hΩ hm he hc (show 0 < (n:ℝ)+1 by positivity) hb)
  apply tendsto_pi_nhds.mpr
  intro s
  by_cases hs : s ∈ E
  · simp only [indicator_of_mem hs]
    exact ((hd s hs).tendsto_limit (mul_pos hb (exp_pos s)).le).comp
      (ht.atTop_mul_const (exp_pos s))
  · simp only [indicator_of_notMem hs]
    exact tendsto_const_nhds

/-- A single null set suffices for every positive arm length.
No regularity of the net at an exceptional radius is used. -/
theorem netArm.representative (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hc : ∀ᵐ s, CircleCover M (exp s)) (hd : ∀ᵐ s, Law (netContact Ω M (exp s))) :
    ∃ F : ℝ → ℝ → ℝ, SameArms (netArm Ω M) F ∧
      (∀ s u, 0 < u → 0 ≤ F (exp s) u) ∧ Measurable (Function.uncurry (relativeArm F)) := by
  obtain ⟨N,hN,hn,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp (hc.and hd))
  let E := Nᶜ
  have he (s : ℝ) (hs : s ∈ E) : CircleCover M (exp s) ∧ Law (netContact Ω M (exp s)) :=
    by_contra fun h => hs (hN h)
  let F (r u : ℝ) := if 0 < u then E.indicator (fun s => netArm Ω M (exp s) u) (log r) else 0
  have hf (s u : ℝ) (hu : 0 < u) : F (exp s) u = E.indicator (fun s => netArm Ω M (exp s) u) s := by
    simp only [F,ite_eq_left hu,log_exp]
  refine ⟨F,?_,?_,measurable_positive ?_ ?_ ?_⟩
  · have ha : ∀ᵐ s, s ∈ E := by simpa only [ae_iff, E,mem_compl_iff,not_not,ofPred_mem_eq] using hzero
    filter_upwards [ha] with s hs u hu
    rw [hf s u hu,indicator_of_mem hs]
  · intro s u hu
    rw [hf s u hu]
    exact indicator_nonneg (fun _ _ => netArm.nonneg _ _ _ _) _
  · intro v hv
    have heq : relativeArm F v = E.indicator (fun s => netArm Ω M (exp s) (v*exp s)) := by
      funext s
      rw [relativeArm,hf _ _ (mul_pos hv (exp_pos s))]
      by_cases hs : s ∈ E
      · rw [indicator_of_mem hs,indicator_of_mem hs]
      · rw [indicator_of_notMem hs,indicator_of_notMem hs]
    rw [heq]
    exact measurable_limit_on_good hΩ hm hn.compl (fun s hs => (he s hs).1)
      (fun s hs => (he s hs).2) hv
  · intro s
    by_cases hs : s ∈ E
    · have hu := (he s hs).2.limit_concave.continuousOn_interior
      rw [interior_Ici] at hu
      apply (hu.comp (continuous_id.mul_const (exp s)).continuousOn
        (fun _ hv => mul_pos hv (exp_pos s))).congr
      intro v hv
      dsimp only [Function.comp_apply,id]
      rw [relativeArm,hf _ _ (mul_pos hv (exp_pos s)),indicator_of_mem hs]
      rfl
    · apply continuousOn_const.congr
      intro v hv
      dsimp only
      rw [relativeArm,hf _ _ (mul_pos hv (exp_pos s)),indicator_of_notMem hs]
  · intro v hv s
    rw [relativeArm]
    exact ite_eq_right (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hv (exp_pos s).le))

end UniqueCFT.Selection.FiniteArm
end
