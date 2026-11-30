module

public import NonzeroQFT.RegularityDiskBasis
public import NonzeroQFT.RegularityDensity
public import NonzeroQFT.RegularityUniformAnalytic
import NonzeroQFT.EuclideanTranslationTest
import NonzeroQFT.OSSymmetry

/-! Partial coordinate charts for mollified moments in native strict-cut directions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Filter Set Metric
open scoped Topology

/-- For fixed radius each mollified moment is continuous in all its centers, also at
configurations with tied projections or coincident points. -/
theorem RepresentsFieldMoments.continuous_mollifiedMoment {μ : FieldLaw} {M : MomentDistribution}
    (h : RepresentsFieldMoments μ M) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun x : Config 2 n => mollifiedMoment μ x ε hε) := by
  let b := unitBumpTest 0 ε hε
  obtain ⟨_,T,hT,_⟩ := h n (fun _ => b)
  have ht (x : Config 2 n) :
      IsRealTensor (fun i => shiftProbe (x i) b) (T.compSubConstCLM ℝ x) := by
    intro z
    rw [SchwartzMap.compSubConstCLM_apply,hT]
    rfl
  have hc : Continuous (fun x : Config 2 n => (mollifiedMoment μ x ε hε : ℂ)) :=
    ((M n).continuous.comp (continuous_schwartz_shift T)).congr (fun x => h.apply_realTensor (ht x))
  exact Complex.continuous_re.comp hc

/-- In any finite collection of directions admitting common complex disk extensions,
the cut coordinates have a common disk around every sufficiently close configuration.
The directions need not span the physical configuration space. -/
theorem exists_mollifiedMoment_partial_chart_of_disk_directions {μ : FieldLaw} {M : MomentDistribution}
    (hm : RepresentsFieldMoments μ M) {n : ℕ} (x : Config 2 n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (E : (ι → ℝ) →L[ℝ] Config 2 n)
    (hdir : ∀ i, HasLocalMomentDiskDirection μ x (E (Pi.single i 1))) :
    ∃ η > (0 : ℝ), ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ (y : Config 2 n), dist y x ≤ η → ∀ ε (hε : 0 < ε), ε ≤ η →
        ContinuousOn (fun u => mollifiedMoment μ (y + E u) ε hε) (closedBall 0 r) ∧
        ∀ i (u : ι → ℝ), ‖u‖ ≤ r → ∃ G : ℂ → ℂ,
          DifferentiableOn ℂ G (ball 0 (2*r)) ∧ (∀ z ∈ ball 0 (2*r), ‖G z‖ ≤ B) ∧
          ∀ t : ℝ, |t| ≤ r → G t = (mollifiedMoment μ (y + E (Function.update u i t)) ε hε : ℂ) := by
  obtain ⟨R,hR,B,hB,H⟩ := exists_uniform_localMomentDiskDirections _ hdir
  let η := R/2
  have hη : 0 < η := half_pos hR
  obtain ⟨s,hs,hmap⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (E.continuous.continuousAt.preimage_mem_nhds
      (show ball (E 0) η ∈ 𝓝 (E 0) from ball_mem_nhds _ hη))
  let r := min s η
  have hr := lt_min hs hη
  have hrR : 2*r ≤ R := by linarith [show r ≤ R/2 from min_le_right _ _]
  refine ⟨η,hη,r,hr,B,hB,fun y hy ε hε heη => ⟨?_, fun i u hu => ?_⟩⟩
  · exact ((hm.continuous_mollifiedMoment n ε hε).comp (continuous_const.add E.continuous)).continuousOn
  let b := Function.update u i 0
  have hb : ‖b‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro j
    by_cases hj : j = i
    · simp [b,hj,hr.le]
    · rw [show b j = u j from Function.update_of_ne hj _ _]
      exact (norm_le_pi_norm u j).trans hu
  have he : dist (E b) (E 0) < η := hmap ((mem_closedBall_zero_iff).mpr (hb.trans (min_le_left _ _)))
  have hd : dist (y + E b) x ≤ R := by
    have h' := dist_triangle (y + E b) y x
    have heq : dist (y + E b) y = ‖E b‖ := by simp [dist_eq_norm]
    rw [heq] at h'
    have he' : ‖E b‖ < R/2 := by simpa [η] using he
    linarith only [h',he',show dist y x ≤ R/2 from hy]
  obtain ⟨G,hG,hbound,hreal⟩ := H i _ hd hε (heη.trans (half_le_self hR.le))
  refine ⟨G,hG.mono (ball_subset_ball hrR),fun z hz => hbound z (ball_subset_ball hrR hz),fun t ht => ?_⟩
  have hs' : |t| < R := ht.trans_lt (by linarith)
  rw [hreal t hs']
  have hup : Function.update u i t = b + t • Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [b,hj,Pi.single_eq_of_ne]
  rw [hup,map_add,map_smul,add_assoc]

/-- The half-plane form of the partial coordinate chart for strict-cut directions. -/
theorem exists_mollifiedMoment_partial_chart {μ : FieldLaw} {M : MomentDistribution}
    (hm : RepresentsFieldMoments μ M) {n : ℕ} (x : Config 2 n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (E : (ι → ℝ) →L[ℝ] Config 2 n)
    (hdir : ∀ i, HasLocalMomentDirection μ x (E (Pi.single i 1))) :
    ∃ η > (0 : ℝ), ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ (y : Config 2 n), dist y x ≤ η → ∀ ε (hε : 0 < ε), ε ≤ η →
        ContinuousOn (fun u => mollifiedMoment μ (y + E u) ε hε) (closedBall 0 r) ∧
        ∀ i (u : ι → ℝ), ‖u‖ ≤ r → ∃ G : ℂ → ℂ,
          DifferentiableOn ℂ G (ball 0 (2*r)) ∧ (∀ z ∈ ball 0 (2*r), ‖G z‖ ≤ B) ∧
          ∀ t : ℝ, |t| ≤ r → G t = (mollifiedMoment μ (y + E (Function.update u i t)) ε hε : ℂ) :=
  exists_mollifiedMoment_partial_chart_of_disk_directions hm x E (fun i => (hdir i).disk)

/-- The smoothed fields extend jointly in any finite family of directions with disk bounds.
One complex ball and one modulus bound work for every nearby base point and small radius. -/
theorem exists_mollifiedMoment_partial_extension_of_disk_directions {μ : FieldLaw} {M : MomentDistribution}
    (hm : RepresentsFieldMoments μ M) {n : ℕ} (x : Config 2 n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (E : (ι → ℝ) →L[ℝ] Config 2 n)
    (hdir : ∀ i, HasLocalMomentDiskDirection μ x (E (Pi.single i 1))) :
    ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
      ∀ ε (he : 0 < ε), ε ≤ η → ∃ G : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ G (ball 0 ρ) ∧
        (∀ z ∈ ball 0 ρ, ‖G z‖ ≤ B) ∧ ∀ u ∈ ball (0 : ι → ℝ) ρ,
          G (fun i => (u i : ℂ)) = (mollifiedMoment μ (y + E u) ε he : ℂ) := by
  obtain ⟨η,hη,r,hr,B,hB,H⟩ := exists_mollifiedMoment_partial_chart_of_disk_directions hm x E hdir
  let J := {p : Config 2 n × ℝ // dist p.1 x ≤ η ∧ 0 < p.2 ∧ p.2 ≤ η}
  let f (j : J) (u : ι → ℝ) := mollifiedMoment μ (j.1.1 + E u) j.1.2 j.2.2.1
  obtain ⟨ρ,hρ,C,hC,G⟩ := exists_uniform_analytic_extension_of_bounded_coordinate_sections f hr hB
    (fun j => (H j.1.1 j.2.1 j.1.2 j.2.2.1 j.2.2.2).1)
    (fun j => (H j.1.1 j.2.1 j.1.2 j.2.2.1 j.2.2.2).2)
  exact ⟨η,hη,ρ,hρ,C,hC,fun y hy ε he hε => G ⟨(y,ε),hy,he,hε⟩⟩

/-- A half-plane in each strict-cut direction suffices for the partial joint extension. -/
theorem exists_mollifiedMoment_partial_extension {μ : FieldLaw} {M : MomentDistribution}
    (hm : RepresentsFieldMoments μ M) {n : ℕ} (x : Config 2 n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (E : (ι → ℝ) →L[ℝ] Config 2 n)
    (hdir : ∀ i, HasLocalMomentDirection μ x (E (Pi.single i 1))) :
    ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
      ∀ ε (he : 0 < ε), ε ≤ η → ∃ G : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ G (ball 0 ρ) ∧
        (∀ z ∈ ball 0 ρ, ‖G z‖ ≤ B) ∧ ∀ u ∈ ball (0 : ι → ℝ) ρ,
          G (fun i => (u i : ℂ)) = (mollifiedMoment μ (y + E u) ε he : ℂ) :=
  exists_mollifiedMoment_partial_extension_of_disk_directions hm x E (fun i => (hdir i).disk)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
