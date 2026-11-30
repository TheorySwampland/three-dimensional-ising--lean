module

public import NonzeroQFT.RegularityMoment
public import NonzeroQFT.RegularityCauchy
public import NonzeroQFT.RegularityHolomorphicLimit

/-! A physical direction carrying uniform holomorphic extensions of all narrow smearings. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Filter Set Metric
open scoped Topology NNReal

/-- A common right half-plane and modulus bound work for translations in direction `v`,
at all nearby configurations and every sufficiently small mollifier radius. -/
def HasLocalMomentDirection {n : ℕ} (μ : FieldLaw) (x v : Config 2 n) : Prop :=
  ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
    ∀ {ε : ℝ} (he : 0 < ε), ε ≤ η → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z | -δ < z.re} ∧ (∀ z, -δ < z.re → ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, -δ < t → G t = (mollifiedMoment μ (y + t • v) ε he : ℂ)

theorem HasLocalMomentDirection.oscillation {n : ℕ} {μ : FieldLaw} {x v : Config 2 n}
    (h : HasLocalMomentDirection μ x v) :
    ∃ η > (0 : ℝ), ∃ C : ℝ≥0, ∀ y : Config 2 n, dist y x ≤ η →
      ∀ {ε : ℝ} (he : 0 < ε), ε ≤ η → ∀ t : ℝ, |t| ≤ η →
      |mollifiedMoment μ (y + t • v) ε he - mollifiedMoment μ y ε he| ≤ C * |t| := by
  obtain ⟨δ,hδ,η,hη,B,hB,H⟩ := h
  refine ⟨min η (δ/4), lt_min hη (by positivity), ⟨2*B/δ, by positivity⟩, fun y hy ε he heη t ht => ?_⟩
  obtain ⟨G,hG,hbound,hreal⟩ := H y (hy.trans (min_le_left _ _)) he (heη.trans (min_le_left _ _))
  have ht' := ht.trans (min_le_right η (δ/4))
  have hh := norm_sub_le_of_bounded_halfPlane hδ hG hbound ht'
  have h0 : G 0 = (mollifiedMoment μ y ε he : ℂ) := by simpa using hreal 0 (by linarith)
  rw [hreal t (by linarith [(abs_le.mp ht').1]), h0, ← Complex.ofReal_sub] at hh
  change _ ≤ (2 * B / δ) * |t|
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hh

/-- Restricting the configuration parameter or the radii to a common neighborhood
preserves all directions of a finite family. -/
theorem exists_uniform_localMomentDirections {n : ℕ} {μ : FieldLaw} {x : Config 2 n}
    {ι : Type*} [Fintype ι] (v : ι → Config 2 n) (h : ∀ i, HasLocalMomentDirection μ x (v i)) :
    ∃ R > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (i : ι) (y : Config 2 n), dist y x ≤ R →
      ∀ {ε : ℝ} (he : 0 < ε), ε ≤ R → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z | -R < z.re} ∧ (∀ z, -R < z.re → ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, -R < t → G t = (mollifiedMoment μ (y + t • v i) ε he : ℂ) := by
  unfold HasLocalMomentDirection at h
  choose δ hδ η hη B hB H using h
  have hnear (i : ι) : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ min (δ i) (η i) :=
    ((eventually_lt_nhds (lt_min (hδ i) (hη i))).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hmin⟩ := (hpos.and (eventually_all.mpr hnear)).exists
  refine ⟨r,hr,∑ i, B i, Finset.sum_nonneg fun i _ => hB i, fun i y hy ε he heη => ?_⟩
  have h₁ := (hmin i).trans (min_le_left _ _)
  have h₂ := (hmin i).trans (min_le_right _ _)
  obtain ⟨G,hG,hbound,hreal⟩ := H i y (hy.trans h₂) he (heη.trans h₂)
  have hside {t : ℝ} (ht : -r < t) : -δ i < t := by linarith
  exact ⟨G,hG.mono (fun _ hz => hside hz), fun z hz => (hbound z (hside hz)).trans
    (Finset.single_le_sum (f := B) (fun q _ => hB q) (Finset.mem_univ i)), fun t ht => hreal t (hside ht)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
