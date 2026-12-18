module

public import StressTensor.Moving
public import StressTensor.Primary.Basic

/-! Continuity is a consequence of convergence for every moving sampling
rule. The diagonal selector below allows repeated mesh values. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

/-- Varying the center on the same mesh detects continuity of the limit. -/
theorem continuous_of_moving {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {f : X → ℝ} (G : ℝ → X → ℝ)
    (h : ∀ x ∈ S, ∀ u : ℝ → X, Tendsto u (𝓝[>] 0) (𝓝 x) →
      Tendsto (fun a => G a (u a)) (𝓝[>] 0) (𝓝 (f x))) : ContinuousOn f S := by
  classical
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra! hb
  obtain ⟨d, _, hd, hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y hy hy' hgap using fun n => hb (d n) (hd n)
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have bad (n : ℕ) : ∃ a, 0 < a ∧ a < d n ∧ ε / 2 < dist (G a (y n)) (f x) := by
    have hlim := (h (y n) (hy n) (fun _ => y n) tendsto_const_nhds).dist
      (tendsto_const_nhds (x := f x))
    exact (eventually_mem_set.mpr self_mem_nhdsWithin |>.and
      ((ht.eventually_lt_const (hd n)).and (hlim.eventually_const_lt
        (lt_of_lt_of_le (half_lt_self hε) (hgap n))))).exists
  choose a ha hd' hagap using bad
  let u (t : ℝ) := if h : t ∈ Set.range a then y h.choose else x
  have hu : Tendsto u (𝓝[>] 0) (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd0.eventually_lt_const hδ)
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range N, t < a n :=
      (eventually_all_finset _).mpr fun n _ => ht.eventually_lt_const (ha n)
    filter_upwards [hall] with t ht'
    by_cases he : t ∈ Set.range a
    · have hN' : N ≤ he.choose := le_of_not_gt fun hlt =>
        (ht' _ (Finset.mem_range.mpr hlt)).ne he.choose_spec.symm
      rw [show u t = y he.choose by simp only [u, dite_eq_left he]]
      exact (hy' _).trans (hN _ hN')
    simpa only [u, dite_eq_right he, dist_self] using hδ
  have ha0 : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n => (ha n).le) (fun n => (hd' n).le) hd0,
      Eventually.of_forall ha⟩
  obtain ⟨j,hj⟩ := (ha0.eventually (Metric.tendsto_nhds.mp (h x hx u hu) _ (half_pos hε))).exists
  have hr : a j ∈ Set.range a := Set.mem_range_self j
  have huj : u (a j) = y hr.choose := by simp only [u, dite_eq_left hr]
  have he := hagap hr.choose
  rw [hr.choose_spec] at he
  rw [huj] at hj
  exact he.not_ge hj.le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {K : MixedKernel}

theorem sample_moving {k : ℕ} {x : Config 2 k} {u : ℝ → Config 2 k}
    (h : Tendsto u (𝓝[>] 0) (𝓝 x)) (i : Fin k) :
    Tendsto (fun a => latticePoint a (sample (u a) a i)) (𝓝[>] 0) (𝓝 (x i)) := by
  refine tendsto_pi_nhds.mpr fun d => ?_
  have ht : Tendsto (fun a : ℝ => a / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (a := (0 : ℝ)) (s := Set.Ioi 0) tendsto_id).div_const (2 : ℝ)
  apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) d).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [dist_comm, Real.dist_eq]
  exact nearest (u a) ha i d

theorem MovingLimit.regular (h : MovingLimit ν z ℓ K) : Primary.Regular K := by
  intro k m A
  refine continuous_of_moving (fun a p =>
    latticeMoment ν z ℓ a (sample p.1 a) (sample p.2 a) A) ?_
  intro p hp u hu
  exact h k m p.1 p.2 hp A (fun a => sample (u a).1 a) (fun a => sample (u a).2 a)
    (sample_moving hu.fst_nhds) (sample_moving hu.snd_nhds)

end StressTensor
end
