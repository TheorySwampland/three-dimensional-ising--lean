module

public import NonzeroQFT.RegularityAnalytic
public import NonzeroQFT.RegularityBasis
public import NonzeroQFT.RegularityDirection

/-! Joint analyticity and convergence at any configuration admitting a full basis
of directions with uniformly controlled holomorphic moment translations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set Metric OsterwalderSchraderAxiom
open scoped Topology

/-- A uniformly bounded family of mollified traces has an unsmeared extension
whose trace agrees with the density at every known point of convergence. -/
theorem exists_unsmeared_direction_section {n : ℕ} {μ : FieldLaw} (v y : Config 2 n)
    {U : Set (Config 2 n)} {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hlim : ∀ a ∈ U, Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ a r r.2) atBot
      (𝓝 (mollifiedDensity μ n a)))
    (H : ∀ {ε : ℝ} (he : 0 < ε), ε ≤ R → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z | -R < z.re} ∧ (∀ z, -R < z.re → ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, -R < t → G t = (mollifiedMoment μ (y + t • v) ε he : ℂ)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -R < z.re} ∧
      (∀ z, -R < z.re → ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, -R < t → y + t • v ∈ U → G t = (mollifiedDensity μ n (y + t • v) : ℂ) := by
  let r (ε : Ioi (0 : ℝ)) := min ε (⟨R, hR⟩ : Ioi (0 : ℝ))
  have hr : Tendsto r atBot atBot :=
    tendsto_atBot.mpr fun c => (eventually_le_atBot c).mono fun _ he => (min_le_left _ _).trans he
  have hf (ε : Ioi (0 : ℝ)) := H (r ε).2 (show (r ε : ℝ) ≤ R from min_le_right _ _)
  choose F hF hbound htr using hf
  obtain ⟨G, hG, hnorm, htrace⟩ := exists_holomorphic_limit_of_norm_le
    (isOpen_lt continuous_const Complex.continuous_re) (l := (atBot : Filter (Ioi (0 : ℝ)))) hB hF hbound
  refine ⟨G, hG, hnorm, fun t ht hy => htrace (t : ℂ) ht ?_⟩
  have hc := (Complex.continuous_ofReal.tendsto _).comp ((hlim _ hy).comp hr)
  exact hc.congr fun ε => (htr ε t ht).symm

/-- A full basis of physical holomorphic translation directions suffices for
analyticity and for pointwise convergence through all positive smearing radii. -/
theorem IsProbeTangent.mollifiedDensity_of_direction_basis {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Config 2 n) (E : (ι → ℝ) ≃L[ℝ] Config 2 n)
    (hdir : ∀ i, HasLocalMomentDirection μ x (E (Pi.single i 1))) :
    AnalyticAt ℝ (mollifiedDensity μ n) x ∧
      Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ x r r.2) atBot
        (𝓝 (mollifiedDensity μ n x)) := by
  obtain ⟨U, hU, hxU, S, hS, K, hK⟩ := exists_mollifiedMoment_lipschitzOnWith_of_basis μ x E
    (fun i => (hdir i).oscillation)
  obtain ⟨M, hM, hρs⟩ := ht.exists_separatedJointRepresentation
  obtain ⟨ρ, hρ, hac⟩ := hρs n
  obtain ⟨hlip, hlim⟩ := hρ.mollifiedDensity_lipschitzOnWith hM hac hU hS (fun _ => hK)
  refine ⟨?_, hlim x hxU⟩
  obtain ⟨R, hR, B, hB, H⟩ := exists_uniform_localMomentDirections _ hdir
  let chart (u : ι → ℝ) := x + E u
  have hchart : Continuous chart := continuous_const.add E.continuous
  have hchart₀ : chart 0 = x := by simp [chart]
  have hn : ball x R ∩ U ∈ 𝓝 (chart 0) := by
    rw [hchart₀]
    exact inter_mem (ball_mem_nhds x hR) (hU.mem_nhds hxU)
  obtain ⟨s, hs, hmap⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hchart.continuousAt.preimage_mem_nhds hn)
  let r := min s (R / 2)
  have hr : 0 < r := lt_min hs (half_pos hR)
  have hrR : 2 * r ≤ R := by linarith only [min_le_right s (R / 2)]
  have hconfig (u : ι → ℝ) (hu : ‖u‖ ≤ r) : chart u ∈ ball x R ∩ U := by
    apply hmap
    simpa only [mem_closedBall, dist_zero_right] using hu.trans (min_le_left _ _)
  have hassoc : AnalyticAt ℝ (mollifiedDensity μ n ∘ chart) 0 := by
    apply analyticAt_of_bounded_coordinate_sections hr hB
    · exact hlip.continuousOn.comp hchart.continuousOn fun u hu =>
        (hconfig u (by simpa only [mem_closedBall, dist_zero_right] using hu)).2
    · intro i u hu
      have hup (t : ℝ) (ht : |t| ≤ r) : ‖Function.update u i t‖ ≤ r := by
        apply (pi_norm_le_iff_of_nonneg hr.le).mpr
        intro j
        by_cases hj : j = i
        · simpa [hj, Real.norm_eq_abs] using ht
        · simpa only [Function.update_of_ne hj] using (norm_le_pi_norm u j).trans hu
      let y := chart (Function.update u i 0)
      have hy : dist y x ≤ R := (mem_ball.mp (hconfig _ (hup 0 (by simpa using hr.le))).1).le
      obtain ⟨G, hG, hnorm, htrace⟩ := exists_unsmeared_direction_section _ y hR hB hlim (H i y hy)
      have hside {z : ℂ} (hz : z ∈ ball 0 (2*r)) : -R < z.re := by
        have hz' := mem_ball_zero_iff.mp hz
        linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
      refine ⟨G, hG.mono (fun _ hz => hside hz), fun z hz => hnorm z (hside hz), fun t ht => ?_⟩
      have heq : chart (Function.update u i t) = y + t • E (Pi.single i 1) := by
        have he : Function.update u i t = Function.update u i 0 + t • Pi.single i 1 := by
          funext j
          by_cases h : j = i <;> simp [h, Pi.single_eq_of_ne]
        rw [he]
        simp only [chart, y, map_add, map_smul, add_assoc]
      have htR : -R < t := by linarith [(abs_le.mp ht).1]
      have hyU := (hconfig _ (hup t ht)).2
      rw [heq] at hyU
      change G t = (mollifiedDensity μ n (chart (Function.update u i t)) : ℂ)
      rw [heq]
      exact htrace t htR hyU
  let inverse (y : Config 2 n) := E.symm (y - x)
  have hshift : AnalyticAt ℝ (fun y : Config 2 n => y - x) x :=
    (analyticAt_id (z := x)).sub (analyticAt_const (v := x) (x := x))
  have hInv : AnalyticAt ℝ inverse x := (E.symm.analyticAt _).comp hshift
  have h₀ : inverse x = 0 := by simp [inverse]
  have ha : AnalyticAt ℝ (mollifiedDensity μ n ∘ chart) (inverse x) := h₀.symm ▸ hassoc
  have he : (mollifiedDensity μ n ∘ chart) ∘ inverse = mollifiedDensity μ n := by
    funext y
    simp [chart, inverse]
  simpa only [he] using ha.comp hInv

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
