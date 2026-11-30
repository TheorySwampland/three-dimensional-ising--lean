module

public import NonzeroQFT.RegularityCoordinate
public import NonzeroQFT.RegularityCut
public import NonzeroQFT.RegularityOrder

/-! Local Lipschitz control from the finitely many physical cuts of an ordered chart. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set Metric Filter
open scoped Topology NNReal Classical

private theorem configurationSuffixShift_eq {n : ℕ} (rank : Equiv.Perm (Fin n))
    (i : Fin 3) (k : Fin n) (t : ℝ) (z : Config 2 n) :
    configurationSuffixShift rank i k.val t z =
      fun j => z j + if k ≤ rank j then t • Pi.single i (1 : ℝ) else 0 := by
  funext j b
  by_cases h : k ≤ rank j
  · have hk : k.val ≤ (rank j).val := h
    by_cases hb : b = i
    · simp [configurationSuffixShift, h, hk, hb]
    · simp [configurationSuffixShift, h, hk, hb]
  · have hk : ¬ k.val ≤ (rank j).val := h
    simp [configurationSuffixShift, h, hk]

/-- A common configuration ball and a common Lipschitz constant suffice for every small
smearing radius. Only the finitely many cut estimates at the central configuration enter. -/
theorem exists_mollifiedMoment_lipschitzOnWith_of_cut {n : ℕ} {x : Config 2 n}
    (hx : DistinctAxisProjections x) (μ : FieldLaw)
    (hcuts : ∀ (i : Fin 3) (S : Set (Fin n)) (a : ℝ), (∀ j ∉ S, x j i < a) →
      (∀ j ∈ S, a < x j i) →
      ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
        ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ η → ∀ {t : ℝ}, |t| ≤ η →
          |mollifiedMoment μ (fun j => y j + if j ∈ S then t • Pi.single i 1 else 0) ε hε -
            mollifiedMoment μ y ε hε| ≤ C * |t|) :
    ∃ R > (0 : ℝ), ∃ K : ℝ≥0, ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ R →
      LipschitzOnWith K (fun y => mollifiedMoment μ y ε hε) (ball x R) := by
  classical
  obtain ⟨rank, hRank⟩ := hx.exists_rank
  have hcut (p : Fin 3 × Fin n) :
      ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
        ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ η → ∀ {t : ℝ}, |t| ≤ η →
        |mollifiedMoment μ (configurationSuffixShift (rank p.1) p.1 p.2.val t y) ε hε -
          mollifiedMoment μ y ε hε| ≤ C * |t| := by
    obtain ⟨a, hL, hU⟩ := exists_strict_rank_cut (fun j => x j p.1) (rank p.1) (hRank p.1) p.2
    let S := {j | p.2 ≤ rank p.1 j}
    obtain ⟨η, hη, C, hC, H⟩ := hcuts p.1 S a hL hU
    refine ⟨η, hη, C, hC, fun y hy ε he he' t ht => ?_⟩
    have heq : configurationSuffixShift (rank p.1) p.1 p.2.val t y =
        fun j => y j + @ite (Point 2) (j ∈ S) (Classical.propDecidable _) (t • Pi.single p.1 1) 0 := by
      rw [configurationSuffixShift_eq]
      funext j
      by_cases hj : p.2 ≤ rank p.1 j <;> simp [S, hj]
    rw [heq]
    exact H y hy he he' ht
  choose η hη C hC H using hcut
  have hnear (p) : ∀ᶠ R : ℝ in 𝓝[>] 0, R ≤ η p :=
    ((eventually_lt_nhds (hη p)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have hpos : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  obtain ⟨R, hR, hRη⟩ := (hpos.and (eventually_all.mpr hnear)).exists
  have hR' : 0 < R := hR
  let B := ∑ p, C p
  have hB : 0 ≤ B := Finset.sum_nonneg fun p _ => hC p
  let K : ℝ≥0 := ⟨2 * (3 : ℝ) * (n : ℝ) * B, by positivity⟩
  refine ⟨R / 4, by positivity, K, fun hε hεR => ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  apply dist_le_of_configurationSuffixShift _ rank hR' hB _ hy hz
  intro i k hk u hu t ht
  let p : Fin 3 × Fin n := (i, ⟨k, hk⟩)
  apply (H p u ((mem_ball.mp hu).le.trans (hRη p)) hε
    (hεR.trans ((by linarith : R / 4 ≤ R).trans (hRη p))) (ht.le.trans (hRη p))).trans
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun q _ => hC q) (Finset.mem_univ p)) (abs_nonneg t)

/-- At every configuration with distinct coordinate projections the actual tangent's
mollified moments have one local Lipschitz constant for all sufficiently small radii. -/
theorem IsProbeTangent.exists_mollifiedMoment_lipschitzOnWith {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : DistinctAxisProjections x) :
    ∃ R > (0 : ℝ), ∃ K : ℝ≥0, ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ R →
      LipschitzOnWith K (fun y => mollifiedMoment μ y ε hε) (ball x R) :=
  exists_mollifiedMoment_lipschitzOnWith_of_cut hx μ
    (ht.exists_local_mollifiedMoment_cut_bound x hx.injective)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
