module

public import NonzeroQFT.RegularityReachableLine
public import NonzeroQFT.RegularityPhysicalChart
public import NonzeroQFT.RegularityInnerTrace
public import NonzeroQFT.RegularityPropagation
public import NonzeroQFT.RegularitySectionContinuity
public import NonzeroQFT.RegularityDiskBasis
public import NonzeroQFT.RegularityAngular

/-! Analyticity of the canonical density at all separated configurations, including tied projections. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Filter Set Metric MeasureTheory AddCircle
open scoped Topology

/-- The inner radius can be chosen uniformly over all real parameters in the longitudinal
disk. The transverse amplitude also keeps every base point inside the physical chart. -/
private theorem exists_positive_propagation_scales {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (V D : ℝ) :
    ∃ r > (0 : ℝ), r < 1 ∧ ∃ c > (0 : ℝ), c * D < η / 2 ∧
      2 * r * V + c * Real.exp 1 * D < ρ := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := eventually_lt_nhds zero_lt_one
  have hv : ∀ᶠ t : ℝ in 𝓝 0, 2*t*V < ρ/2 := by
    apply (continuous_const.mul continuous_id |>.mul continuous_const).continuousAt.eventually_lt continuousAt_const
    simp [hρ]
  have hd₁ : ∀ᶠ t : ℝ in 𝓝 0, t*D < η/2 := by
    apply (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
    simp [hη]
  have hd₂ : ∀ᶠ t : ℝ in 𝓝 0, t*Real.exp 1*D < ρ/2 := by
    apply ((continuous_id.mul continuous_const).mul continuous_const).continuousAt.eventually_lt continuousAt_const
    simp [hρ]
  obtain ⟨r,hr,hr₁,hr₂⟩ := (hpos.and ((h1.and hv).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨c,hc,hc₁,hc₂⟩ := (hpos.and ((hd₁.and hd₂).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,hr,hr₁,c,hc,hc₁,by linarith⟩

/-- At a separated configuration the three-circle interpolation along a reachable line
propagates the ordered chart to each physical direction. Its disk and bound are common
for all nearby configurations and every sufficiently small positive smearing radius. -/
theorem IsProbeTangent.hasLocalMomentDiskDirection_of_injective {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} (hn : 0 < n) (x : Config 2 n) (hx : Function.Injective x) (d : Config 2 n) :
    HasLocalMomentDiskDirection μ x d := by
  obtain ⟨v,hq,η,hη,B,hB,Hline⟩ := ht.exists_ordered_mollifiedMoment_line hn x hx
  obtain ⟨s,hs,ρ,hρ,A,hA,Hgood⟩ := ht.exists_mollifiedMoment_physical_extension hq
  obtain ⟨r,hr,hr₁,c,hc,hcd,hsize⟩ := exists_positive_propagation_scales hη hρ ‖v‖ ‖d‖
  let γ := 1 / (2 * Real.pi)
  let β := 2 * Real.pi * (γ/2)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hβ : 0 < β := mul_pos (by positivity) (half_pos hγ)
  obtain ⟨σ,hσ,K,hK,hout⟩ := exists_uniform_transverse_extension_of_three_circle
    hr hr₁ hA hB hβ hc
  let δ := min s (η/2)
  have hδ : 0 < δ := lt_min hs (half_pos hη)
  refine ⟨δ,hδ,σ,hσ,K,hK,fun y hy ε he hε => ?_⟩
  let f (z : Config 2 n) := mollifiedMoment μ z ε he
  let Y (a : UnitAddCircle) : Config 2 n := y + (c * periodOneSine a) • d
  have hY (a : UnitAddCircle) : dist (Y a) x ≤ η := by
    have habs : |c * periodOneSine a| ≤ c := by
      rw [abs_mul,abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le
        ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe (AddCircle.toCircle a)))
    have hdist : dist (Y a) y = |c * periodOneSine a| * ‖d‖ := by simp [Y,dist_eq_norm,norm_smul]
    have hd := mul_le_mul_of_nonneg_right habs (norm_nonneg d)
    linarith only [dist_triangle (Y a) y x,hdist,hd,hcd,hy.trans (min_le_right s (η/2))]
  have hεη : ε ≤ η := hε.trans ((min_le_right s (η/2)).trans (half_le_self hη.le))
  choose H hH hbound htrace using (fun a => Hline (Y a) (hY a) ε he hεη)
  have hyq : dist (y+v) (x+v) ≤ s := by simpa using hy.trans (min_le_left s (η/2))
  obtain ⟨G,hG,hGbound,hGreal⟩ := Hgood (y+v) hyq ε he (hε.trans (min_le_left _ _))
  have htnear : ∀ᶠ t : ℝ in 𝓝 0, |t| < 5 := by
    simpa using (continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num : |(0 : ℝ)| < 5))
  obtain ⟨M,hm,_⟩ := ht.exists_separatedJointRepresentation
  have hf : Continuous f := hm.continuous_mollifiedMoment n ε he
  have hYc : Continuous Y := by unfold Y periodOneSine; fun_prop
  have hcont := continuous_holomorphic_sections_of_real_trace H isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num : 0 < (5 : ℝ))) hB hH hbound (htnear.mono (fun t hsmall => by
      exact (Complex.continuous_ofReal.comp (hf.comp (hYc.add continuous_const))).congr (fun a => (htrace a t hsmall).symm)))
  have hstrip := exists_inner_transverse_strip (f := f) y v d hc hr hr₁ hsize hH
    (fun a => htnear.mono (fun t hsmall => htrace a t hsmall)) hG hGbound hGreal
  have hinner (z : ℂ) (hz : ‖z‖ = r) (k : ℤ) :
      ‖fourierCoeff (fun a => H a z) k‖ ≤ A * Real.exp (-β * |(k : ℝ)|) := by
    obtain ⟨P,hP,hPb,hPt⟩ := hstrip z hz
    simpa only [β,neg_mul] using norm_fourierCoeff_le_of_strip
      (half_pos hγ) (half_lt_self hγ) k hP hPb hPt
  obtain ⟨P,hP,hPb,hPt⟩ := hout (ball 0 5) (fun z a => H a z) (fun t => (f (y+t • d) : ℂ))
    isOpen_ball (closedBall_subset_ball (by norm_num)) hH (fun z hz => (hcont z hz).aestronglyMeasurable)
    (fun z hz a => hbound a z hz) hinner (hcont 1 (by norm_num)) (fun t => by
      simpa [Y, f] using htrace (t : UnitAddCircle) 1 (by norm_num))
  exact ⟨P,hP.differentiableOn,hPb,hPt⟩

/-- The canonical density of the actual tangent field is real analytic at every
configuration of distinct insertion points. Its defining limit exists through all positive
mollifier radii even at configurations with multiple tied coordinate projections. -/
theorem IsProbeTangent.analyticAt_tendsto_mollifiedDensity_of_injective {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : Function.Injective x) :
    AnalyticAt ℝ (mollifiedDensity μ n) x ∧
      Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ x r r.2) atBot (𝓝 (mollifiedDensity μ n x)) := by
  by_cases hn : 0 < n
  · let e := (Module.finBasis ℝ (Config 2 n)).equivFun.symm.toContinuousLinearEquiv
    exact ht.mollifiedDensity_of_disk_direction_basis x e
      (fun i => ht.hasLocalMomentDiskDirection_of_injective hn x hx _)
  · have hzero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hall : DistinctAxisProjections x := fun _ i => Fin.elim0 i
    exact ⟨ht.analyticAt_mollifiedDensity hall, ht.tendsto_mollifiedMoment hall⟩

/-- The actual tangent density is continuous on the whole separated configuration space. -/
theorem IsProbeTangent.continuousOn_mollifiedDensity_of_injective {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (n : ℕ) : ContinuousOn (mollifiedDensity μ n) {x | Function.Injective x} :=
  fun _ hx => (ht.analyticAt_tendsto_mollifiedDensity_of_injective hx).1.continuousAt.continuousWithinAt

/-- The law's canonical pointwise density represents every compact separated test of
every joint limit along the same reciprocal mesh. -/
theorem CutoffJointConvergenceAlong.hasSeparatedMomentDensity_mollifiedDensity
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw} {M : MomentDistribution}
    {l : Filter ℕ} [l.NeBot] (hc : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l)
    (hle : l ≤ atTop) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) :
    HasSeparatedMomentDensity M (mollifiedDensity μ) := by
  apply (hc.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht).of_continuousRepresentative
  exact fun n _ _ => ⟨ht.continuousOn_mollifiedDensity_of_injective n,
    ae_restrict_of_ae (orderedMollifiedDensity_ae_eq μ n).symm⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
