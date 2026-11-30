module

public import NonzeroQFT.RegularityAnalytic
public import NonzeroQFT.RegularityBasis
public import NonzeroQFT.RegularityDirection
public import NonzeroQFT.RegularityHolomorphicLimit

/-! Local disk extensions along a basis give convergence and joint analyticity. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set Metric OsterwalderSchraderAxiom
open scoped Topology NNReal

private theorem norm_sub_le_of_bounded_disk {G : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hG : DifferentiableOn ℂ G (ball 0 R))
    (hbound : ∀ z ∈ ball 0 R, ‖G z‖ ≤ B) {t : ℝ} (ht : |t| ≤ R / 4) :
    ‖G t - G 0‖ ≤ (2 * B / R) * |t| := by
  let s := closedBall (0 : ℂ) (R / 4)
  have hball (z : ℂ) (hz : z ∈ s) : closedBall z (R / 2) ⊆ ball 0 R := by
    apply closedBall_subset_ball'
    have hz' := mem_closedBall.mp hz
    linarith
  have hdiff (z : ℂ) (hz : z ∈ s) : DifferentiableAt ℂ G z :=
    hG.differentiableAt
      (isOpen_ball.mem_nhds (hball z hz (mem_closedBall_self (by positivity))))
  have hderiv (z : ℂ) (hz : z ∈ s) : ‖deriv G z‖ ≤ 2 * B / R := by
    calc
      ‖deriv G z‖ ≤ B / (R / 2) :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
          (hG.diffContOnCl_ball (hball z hz))
          (fun w hw => hbound w (hball z hz (sphere_subset_closedBall hw)))
      _ = 2 * B / R := by ring
  have hzero : (0 : ℂ) ∈ s := mem_closedBall_self (by positivity)
  have hreal : (t : ℂ) ∈ s := by simpa [s, mem_closedBall, dist_eq_norm] using ht
  simpa using (convex_closedBall (0 : ℂ) (R / 4)).norm_image_sub_le_of_norm_deriv_le
    hdiff hderiv hzero hreal

/-- A common disk and modulus bound control the smeared moments of translating
in direction `v`, uniformly for nearby centers and sufficiently small radii. -/
def HasLocalMomentDiskDirection {n : ℕ} (μ : FieldLaw) (x v : Config 2 n) : Prop :=
  ∃ η > (0 : ℝ), ∃ R > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
    ∀ {ε : ℝ} (he : 0 < ε), ε ≤ η → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 R) ∧ (∀ z ∈ ball 0 R, ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, |t| < R → G t = (mollifiedMoment μ (y + t • v) ε he : ℂ)

/-- Restrict a half-plane of controlled moment translations to its central disk. -/
theorem HasLocalMomentDirection.disk {n : ℕ} {μ : FieldLaw} {x v : Config 2 n}
    (h : HasLocalMomentDirection μ x v) : HasLocalMomentDiskDirection μ x v := by
  obtain ⟨δ, hδ, η, hη, B, hB, H⟩ := h
  refine ⟨η, hη, δ, hδ, B, hB, fun y hy ε he hε => ?_⟩
  obtain ⟨G, hG, hnorm, htrace⟩ := H y hy he hε
  have hsub : ball (0 : ℂ) δ ⊆ {z | -δ < z.re} := by
    intro z hz
    exact (neg_lt_neg (mem_ball_zero_iff.mp hz)).trans_le (abs_le.mp (Complex.abs_re_le_norm z)).1
  exact ⟨G, hG.mono hsub, fun z hz => hnorm z (hsub hz),
    fun t ht => htrace t (by linarith [neg_le_abs t])⟩

private theorem HasLocalMomentDiskDirection.oscillation {n : ℕ} {μ : FieldLaw} {x v : Config 2 n}
    (h : HasLocalMomentDiskDirection μ x v) :
    ∃ η > (0 : ℝ), ∃ C : ℝ≥0, ∀ y : Config 2 n, dist y x ≤ η →
      ∀ {ε : ℝ} (he : 0 < ε), ε ≤ η → ∀ t : ℝ, |t| ≤ η →
      |mollifiedMoment μ (y + t • v) ε he - mollifiedMoment μ y ε he| ≤ C * |t| := by
  obtain ⟨η, hη, R, hR, B, hB, H⟩ := h
  refine ⟨min η (R / 4), lt_min hη (by positivity), ⟨2 * B / R, by positivity⟩,
    fun y hy ε he heη t ht => ?_⟩
  obtain ⟨G, hG, hbound, htrace⟩ := H y (hy.trans (min_le_left _ _)) he (heη.trans (min_le_left _ _))
  have ht' := ht.trans (min_le_right η (R / 4))
  have h := norm_sub_le_of_bounded_disk hR hG hbound ht'
  have hzero : G 0 = (mollifiedMoment μ y ε he : ℂ) := by simpa using htrace 0 (by simpa using hR)
  rw [htrace t (ht'.trans_lt (by linarith)), hzero, ← Complex.ofReal_sub] at h
  change _ ≤ (2 * B / R) * |t|
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

/-- A single disk radius, center neighborhood, smearing scale and bound suffice
for a finite family of controlled directions. -/
theorem exists_uniform_localMomentDiskDirections {n : ℕ} {μ : FieldLaw} {x : Config 2 n}
    {ι : Type*} [Fintype ι] (v : ι → Config 2 n) (h : ∀ i, HasLocalMomentDiskDirection μ x (v i)) :
    ∃ R > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (i : ι) (y : Config 2 n), dist y x ≤ R →
      ∀ {ε : ℝ} (he : 0 < ε), ε ≤ R → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 R) ∧ (∀ z ∈ ball 0 R, ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, |t| < R → G t = (mollifiedMoment μ (y + t • v i) ε he : ℂ) := by
  unfold HasLocalMomentDiskDirection at h
  choose η hη R hR B hB H using h
  have hnear (i : ι) : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ min (η i) (R i) :=
    ((eventually_lt_nhds (lt_min (hη i) (hR i))).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hmin⟩ := (hpos.and (eventually_all.mpr hnear)).exists
  refine ⟨r, hr, ∑ i, B i, Finset.sum_nonneg fun i _ => hB i, fun i y hy ε he heη => ?_⟩
  have h₁ := (hmin i).trans (min_le_left _ _)
  have h₂ := (hmin i).trans (min_le_right _ _)
  obtain ⟨G, hG, hbound, htrace⟩ := H i y (hy.trans h₁) he (heη.trans h₁)
  exact ⟨G, hG.mono (ball_subset_ball h₂), fun z hz => (hbound z (ball_subset_ball h₂ hz)).trans
    (Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ i)),
    fun t ht => htrace t (ht.trans_le h₂)⟩

/-- A common holomorphic domain for the smeared moments gives an unsmeared
section with the same bound and prescribed trace at all known convergence points. -/
theorem exists_unsmeared_moment_section {n : ℕ} {μ : FieldLaw} (v y : Config 2 n)
    {U : Set (Config 2 n)} {D : Set ℂ} (hD : IsOpen D) {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B)
    (hlim : ∀ a ∈ U, Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ a r r.2) atBot
      (𝓝 (mollifiedDensity μ n a)))
    (H : ∀ {ε : ℝ} (he : 0 < ε), ε ≤ η → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G D ∧ (∀ z ∈ D, ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, (t : ℂ) ∈ D → G t = (mollifiedMoment μ (y + t • v) ε he : ℂ)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G D ∧ (∀ z ∈ D, ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, (t : ℂ) ∈ D → y + t • v ∈ U → G t = (mollifiedDensity μ n (y + t • v) : ℂ) := by
  let r (ε : Ioi (0 : ℝ)) := min ε (⟨η, hη⟩ : Ioi (0 : ℝ))
  have hr : Tendsto r atBot atBot :=
    tendsto_atBot.mpr fun c => (eventually_le_atBot c).mono fun _ he => (min_le_left _ _).trans he
  have hf (ε : Ioi (0 : ℝ)) := H (r ε).2 (show (r ε : ℝ) ≤ η from min_le_right _ _)
  choose F hF hbound htr using hf
  obtain ⟨G, hG, hnorm, htrace⟩ := exists_holomorphic_limit_of_norm_le
    hD (l := (atBot : Filter (Ioi (0 : ℝ)))) hB hF hbound
  refine ⟨G, hG, hnorm, fun t ht hy => htrace (t : ℂ) ht ?_⟩
  have hc := (Complex.continuous_ofReal.tendsto _).comp ((hlim _ hy).comp hr)
  exact hc.congr fun ε => (htr ε t ht).symm

/-- In a neighborhood where the smeared moments converge, the density inherits
the common disk bounds for each member of a finite family of directions. -/
theorem exists_mollifiedDensity_coordinate_sections {μ : FieldLaw}
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Config 2 n) (E : (ι → ℝ) →L[ℝ] Config 2 n)
    (hdir : ∀ i, HasLocalMomentDiskDirection μ x (E (Pi.single i 1)))
    {U : Set (Config 2 n)} (hU : IsOpen U) (hxU : x ∈ U)
    (hcont : ContinuousOn (mollifiedDensity μ n) U)
    (hlim : ∀ a ∈ U, Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ a r r.2) atBot
      (𝓝 (mollifiedDensity μ n a))) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ContinuousOn (fun u => mollifiedDensity μ n (x + E u)) (closedBall 0 r) ∧
      ∀ i (u : ι → ℝ), ‖u‖ ≤ r → ∃ G : ℂ → ℂ,
        DifferentiableOn ℂ G (ball 0 (2 * r)) ∧ (∀ z ∈ ball 0 (2 * r), ‖G z‖ ≤ B) ∧
        ∀ t : ℝ, |t| ≤ r → G t = (mollifiedDensity μ n (x + E (Function.update u i t)) : ℂ) := by
  obtain ⟨R, hR, B, hB, H⟩ := exists_uniform_localMomentDiskDirections _ hdir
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
  have hrealDisk (t : ℝ) : (t : ℂ) ∈ ball 0 R ↔ |t| < R := by
    simp only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨r, hr, B, hB, ?_, fun i u hu => ?_⟩
  · exact hcont.comp hchart.continuousOn fun u hu =>
      (hconfig u (by simpa only [mem_closedBall, dist_zero_right] using hu)).2
  have hup (t : ℝ) (ht : |t| ≤ r) : ‖Function.update u i t‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro j
    by_cases hj : j = i
    · simpa [hj, Real.norm_eq_abs] using ht
    · simpa only [Function.update_of_ne hj] using (norm_le_pi_norm u j).trans hu
  let y := chart (Function.update u i 0)
  have hy : dist y x ≤ R := (mem_ball.mp (hconfig _ (hup 0 (by simpa using hr.le))).1).le
  obtain ⟨G, hG, hnorm, htrace⟩ := exists_unsmeared_moment_section _ y
    (D := ball 0 R) isOpen_ball hR hB hlim fun he hε => by
      obtain ⟨F, hF, hbound, htr⟩ := H i y hy he hε
      exact ⟨F, hF, hbound, fun t ht => htr t ((hrealDisk t).mp ht)⟩
  refine ⟨G, hG.mono (ball_subset_ball hrR),
    fun z hz => hnorm z (ball_subset_ball hrR hz), fun t ht => ?_⟩
  have heq : chart (Function.update u i t) = y + t • E (Pi.single i 1) := by
    have he : Function.update u i t = Function.update u i 0 + t • Pi.single i 1 := by
      funext j
      by_cases h : j = i <;> simp [h, Pi.single_eq_of_ne]
    rw [he]
    simp only [chart, y, map_add, map_smul, add_assoc]
  have htR := (hrealDisk t).mpr (ht.trans_lt (by linarith))
  have hyU := (hconfig _ (hup t ht)).2
  rw [heq] at hyU
  change G t = (mollifiedDensity μ n (chart (Function.update u i t)) : ℂ)
  rw [heq]
  exact htrace t htR hyU

/-- A basis of physical translation directions with common local disk bounds
gives analyticity of the canonical density and convergence along all positive radii. -/
theorem IsProbeTangent.mollifiedDensity_of_disk_direction_basis {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Config 2 n) (E : (ι → ℝ) ≃L[ℝ] Config 2 n)
    (hdir : ∀ i, HasLocalMomentDiskDirection μ x (E (Pi.single i 1))) :
    AnalyticAt ℝ (mollifiedDensity μ n) x ∧
      Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ x r r.2) atBot
        (𝓝 (mollifiedDensity μ n x)) := by
  obtain ⟨U, hU, hxU, S, hS, K, hK⟩ := exists_mollifiedMoment_lipschitzOnWith_of_basis μ x E
    (fun i => (hdir i).oscillation)
  obtain ⟨M, hM, hρs⟩ := ht.exists_separatedJointRepresentation
  obtain ⟨ρ, hρ, hac⟩ := hρs n
  obtain ⟨hlip, hlim⟩ := hρ.mollifiedDensity_lipschitzOnWith hM hac hU hS (fun _ => hK)
  obtain ⟨r, hr, B, hB, hcont, hsec⟩ := exists_mollifiedDensity_coordinate_sections x
    E.toContinuousLinearMap hdir hU hxU hlip.continuousOn hlim
  refine ⟨?_, hlim x hxU⟩
  let chart (u : ι → ℝ) := x + E u
  have hassoc : AnalyticAt ℝ (mollifiedDensity μ n ∘ chart) 0 :=
    analyticAt_of_bounded_coordinate_sections hr hB hcont hsec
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
