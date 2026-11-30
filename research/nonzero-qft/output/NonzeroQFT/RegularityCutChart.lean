module

public import NonzeroQFT.Regularity
public import NonzeroQFT.RegularitySuffixBasis

/-! Uniform one-variable holomorphic extensions in a full basis of strict cuts. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set Filter Metric
open scoped Topology Classical

private theorem exists_mollifiedDensity_suffix_extensions {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : DistinctAxisProjections x)
    (rank : Fin 3 → Equiv.Perm (Fin n)) (hRank : ∀ i, StrictMono (fun k => x ((rank i).symm k) i)) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ (p : Fin 3 × Fin n) (y : Config 2 n), dist y x ≤ η →
        ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -δ < z.re} ∧ (∀ z, -δ < z.re → ‖G z‖ ≤ B) ∧
          ∀ t : ℝ, -δ < t →
            DistinctAxisProjections (configurationSuffixShift (rank p.1) p.1 p.2.val t y) →
            G t = (mollifiedDensity μ n (configurationSuffixShift (rank p.1) p.1 p.2.val t y) : ℂ) := by
  have hcut (p : Fin 3 × Fin n) :
      ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
        ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -δ < z.re} ∧ (∀ z, -δ < z.re → ‖G z‖ ≤ B) ∧
          ∀ t : ℝ, -δ < t →
            DistinctAxisProjections (configurationSuffixShift (rank p.1) p.1 p.2.val t y) →
            G t = (mollifiedDensity μ n (configurationSuffixShift (rank p.1) p.1 p.2.val t y) : ℂ) := by
    obtain ⟨a, hL, hU⟩ := exists_strict_rank_cut (fun j => x j p.1) (rank p.1) (hRank p.1) p.2
    let S : Set (Fin n) := {j | p.2 ≤ rank p.1 j}
    obtain ⟨δ, hδ, η, hη, B, hB, H⟩ :=
      ht.exists_local_mollifiedDensity_cut_extension x hx.injective p.1 S a hL hU
    refine ⟨δ, hδ, η, hη, B, hB, fun y hy => ?_⟩
    obtain ⟨G, hG, hnorm, htrace⟩ := H y hy
    refine ⟨G, hG, hnorm, fun t hside hY => ?_⟩
    have heq : configurationSuffixShift (rank p.1) p.1 p.2.val t y =
        fun j => y j + @ite (Point 2) (j ∈ S) (Classical.propDecidable _) (t • Pi.single p.1 1) 0 := by
      rw [configurationSuffixShift_eq_add]
      funext j
      by_cases hj : p.2 ≤ rank p.1 j
      · simp [S, hj, show p.2.val ≤ (rank p.1 j).val from hj]
      · simp [S, hj, show ¬ p.2.val ≤ (rank p.1 j).val from hj]
    rw [heq] at hY ⊢
    exact htrace t hside hY
  choose δ hδ η hη B hB H using hcut
  have hnear (p : Fin 3 × Fin n) : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ min (δ p) (η p) :=
    ((eventually_lt_nhds (lt_min (hδ p) (hη p))).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrmin⟩ := (hpos.and (eventually_all.mpr hnear)).exists
  refine ⟨r, hr, r, hr, ∑ p, B p, Finset.sum_nonneg (fun p _ => hB p), fun p y hy => ?_⟩
  have hpδ := (hrmin p).trans (min_le_left _ _)
  have hpη := (hrmin p).trans (min_le_right _ _)
  obtain ⟨G, hG, hnorm, htrace⟩ := H p y (hy.trans hpη)
  have hside {s : ℝ} (hs : -r < s) : -δ p < s := by linarith
  refine ⟨G, hG.mono (fun z hz => hside hz), fun z hz => (hnorm z (hside hz)).trans ?_,
    fun t ht' => htrace t (hside ht')⟩
  exact Finset.single_le_sum (f := B) (fun q _ => hB q) (Finset.mem_univ p)

private theorem norm_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ} (hr : 0 ≤ r)
    (u : ι → ℝ) (p : ι) (t : ℝ) (hu : ‖u‖ ≤ r) (ht : |t| ≤ r) :
    ‖Function.update u p t‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro q
  by_cases hq : q = p
  · subst q
    simpa only [Function.update_self, Real.norm_eq_abs] using ht
  · rw [Function.update_of_ne hq]
    exact (norm_le_pi_norm u q).trans hu

/-- Near an ordered configuration, the density in cut-increment coordinates is continuous
and its separate holomorphic extensions share one disk and one bound. The real argument
of a section replaces the chosen increment while the other increments are held fixed. -/
theorem IsProbeTangent.exists_mollifiedDensity_cut_chart {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : DistinctAxisProjections x) :
    ∃ (rank : Fin 3 → Equiv.Perm (Fin n)) (r : ℝ), 0 < r ∧ ∃ B ≥ (0 : ℝ),
      (ContinuousOn (fun u => mollifiedDensity μ n (x + cutIncrementEquiv rank u)) (closedBall 0 r)) ∧
      ∀ (p : Fin 3 × Fin n) (u : (Fin 3 × Fin n) → ℝ), ‖u‖ ≤ r →
        ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 (2 * r)) ∧
          (∀ z ∈ ball 0 (2 * r), ‖G z‖ ≤ B) ∧
          ∀ t : ℝ, |t| ≤ r →
            G t = (mollifiedDensity μ n (x + cutIncrementEquiv rank (Function.update u p t)) : ℂ) := by
  obtain ⟨rank, hRank⟩ := hx.exists_rank
  obtain ⟨δ, hδ, η, hη, B, hB, H⟩ := exists_mollifiedDensity_suffix_extensions ht hx rank hRank
  let E := cutIncrementEquiv rank
  let chart (u : (Fin 3 × Fin n) → ℝ) := x + E u
  have hchart : Continuous chart := continuous_const.add E.continuous
  have hchart₀ : chart 0 = x := by simp [chart]
  let ordered := {y : Config 2 n | DistinctAxisProjections y}
  have hn : ball x η ∩ ordered ∈ 𝓝 (chart 0) := by
    rw [hchart₀]
    exact inter_mem (ball_mem_nhds x hη) ((isOpen_distinctAxisProjections n).mem_nhds hx)
  obtain ⟨s, hs, hmap⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hchart.continuousAt.preimage_mem_nhds hn)
  let r := min s (δ / 2)
  have hr : 0 < r := lt_min hs (half_pos hδ)
  have hrδ : 2 * r ≤ δ := by linarith only [min_le_right s (δ / 2)]
  have hconfig (u : (Fin 3 × Fin n) → ℝ) (hu : ‖u‖ ≤ r) : chart u ∈ ball x η ∩ ordered := by
    apply hmap
    simpa only [mem_closedBall, dist_zero_right] using hu.trans (min_le_left s (δ / 2))
  refine ⟨rank, r, hr, B, hB, ?_, ?_⟩
  · apply (ht.continuousOn_mollifiedDensity n).comp hchart.continuousOn
    intro u hu
    exact (hconfig u (by simpa only [mem_closedBall, dist_zero_right] using hu)).2
  · intro p u hu
    let y := chart (Function.update u p 0)
    have hy : dist y x ≤ η :=
      (mem_ball.mp (hconfig _ (norm_update_le hr.le u p 0 hu (by simp [hr.le]))).1).le
    obtain ⟨G, hG, hnorm, htrace⟩ := H p y hy
    have hside (z : ℂ) (hz : z ∈ ball 0 (2 * r)) : -δ < z.re := by
      have hz' := mem_ball_zero_iff.mp hz
      linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
    refine ⟨G, hG.mono hside, fun z hz => hnorm z (hside z hz), fun t ht' => ?_⟩
    have htδ : -δ < t := by linarith [(abs_le.mp ht').1]
    have heq : chart (Function.update u p t) =
        configurationSuffixShift (rank p.1) p.1 p.2.val t y :=
      cutIncrementEquiv_update rank x p u t
    have hY : DistinctAxisProjections (chart (Function.update u p t)) :=
      (hconfig _ (norm_update_le hr.le u p t hu ht')).2
    have hY' : DistinctAxisProjections (configurationSuffixShift (rank p.1) p.1 p.2.val t y) :=
      heq ▸ hY
    exact (htrace t htδ hY').trans (congrArg (fun z => (mollifiedDensity μ n z : ℂ)) heq.symm)

/-- Analyticity at zero in cut-increment coordinates gives analyticity at the
center of the configuration chart. -/
theorem analyticAt_of_cutIncrementEquiv {n : ℕ} {f : Config 2 n → ℝ} {x : Config 2 n}
    (rank : Fin 3 → Equiv.Perm (Fin n))
    (h : AnalyticAt ℝ (fun u => f (x + cutIncrementEquiv rank u)) 0) : AnalyticAt ℝ f x := by
  let E := cutIncrementEquiv rank
  let inverse (y : Config 2 n) := E.symm (y - x)
  have hshift : AnalyticAt ℝ (fun y : Config 2 n => y - x) x :=
    (analyticAt_id (z := x)).sub (analyticAt_const (v := x) (x := x))
  have hinverse : AnalyticAt ℝ inverse x := (E.symm.analyticAt _).comp hshift
  have hzero : inverse x = 0 := by simp [inverse]
  have h₀ : AnalyticAt ℝ (fun u => f (x + E u)) (inverse x) := hzero.symm ▸ h
  have hfun : (fun u => f (x + E u)) ∘ inverse = f := by
    funext y
    simp [inverse]
  simpa only [hfun] using h₀.comp hinverse

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
