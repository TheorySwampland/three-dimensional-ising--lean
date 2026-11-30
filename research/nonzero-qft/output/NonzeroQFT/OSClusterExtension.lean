module

public import NonzeroQFT.OS
public import NonzeroQFT.OSClusterApprox
public import NonzeroQFT.OSClusterDomination

/-! Clustering of real products implies E4 for arbitrary compact joint Schwartz tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

private def clusterCovariance (M : MomentDistribution) {n m : ℕ} (F : Test 2 n) (G : Test 2 m)
    (v : Point 2) : ℂ := M (n + m) (clusterTensor F G v) - M n F * M m G

/-- The connected two-block functional is bounded by the product of the two envelope
constants, uniformly under translation of the second block. -/
private theorem exists_clusterCovariance_bound
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {l : Filter ℕ} [l.NeBot] {μ : FieldLaw}
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ j, 0 < a j)
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M)
    (n m : ℕ) (ψ φ : RealTest) :
    ∃ C > (0 : ℝ), ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → ∀ (F : Test 2 n) (G : Test 2 m),
      (∀ x, ‖F x‖ ≤ A * ∏ i, ψ (x i)) → (∀ x, ‖G x‖ ≤ B * ∏ j, φ (x j)) →
      ∀ v, ‖clusterCovariance M F G v‖ ≤ C * (A * B) := by
  let C := clusterDominationConstant μ n m ψ φ
  let Cf := clusterDominationConstant μ n 0 ψ 0
  let Cg := clusterDominationConstant μ m 0 φ 0
  have hC : 0 < C := clusterDominationConstant_pos _ _ _ _ _
  have hCf : 0 < Cf := clusterDominationConstant_pos _ _ _ _ _
  have hCg : 0 < Cg := clusterDominationConstant_pos _ _ _ _ _
  refine ⟨C + Cf * Cg, by positivity, ?_⟩
  intro A B hA hB F G hF hG v
  have hFG := hc.norm_le_clusterDomination ha hrep heuc n m ψ φ v (A * B)
    (mul_nonneg hA hB) (clusterTensor F G v) (fun x => by
      rw [clusterTensor_apply, norm_mul]
      convert mul_le_mul (hF (fun i => x (Fin.castAdd m i)))
        (hG (fun j => x (Fin.natAdd n j) - v)) (norm_nonneg _) ((norm_nonneg _).trans (hF _))
        using 1
      ring)
  have h₁ := hc.norm_le_singleDomination ha hrep heuc n ψ A hA F hF
  have h₂ := hc.norm_le_singleDomination ha hrep heuc m φ B hB G hG
  unfold clusterCovariance
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add hFG (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))).trans_eq
    (by dsimp [C, Cf, Cg]; ring)

private theorem clusterCovariance_decompose (M : MomentDistribution) {n m : ℕ}
    (F P : Test 2 n) (G Q : Test 2 m) (v : Point 2) :
    clusterCovariance M F G v = (clusterCovariance M (F-P) G v +
      clusterCovariance M P (G-Q) v) + clusterCovariance M P Q v := by
  have hL : clusterTensor (F-P) G v = clusterTensor F G v - clusterTensor P G v := by
    ext x
    simp [sub_mul]
  have hR : clusterTensor P (G-Q) v = clusterTensor P G v - clusterTensor P Q v := by
    ext x
    simp [mul_sub]
  simp [clusterCovariance, hL, hR, sub_mul, mul_sub]
  ring

/-- Uniform compact tensor approximation, together with positivity of the joint
correlations and stationarity of field moments, extends product clustering to all
compact joint test functions required by OS-I. -/
theorem RealTensorClustering.compactTestClustering
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {l : Filter ℕ} [l.NeBot] {μ : FieldLaw}
    (h : RealTensorClustering M) (hc : CutoffJointConvergenceAlong ν.val p a M l)
    (ha : ∀ j, 0 < a j) (hrep : RepresentsFieldMoments μ M)
    (heuc : IsEuclideanInvariant M) : CompactTestClustering M := by
  intro n m F G hF hG ε hε
  obtain ⟨ψ, _, hψ, ⟨A, hA, hFbound⟩, hFapprox⟩ := exists_realTensorSpan_approx F hF
  obtain ⟨φ, _, _, ⟨B, hB, hGbound⟩, hGapprox⟩ := exists_realTensorSpan_approx G hG
  obtain ⟨C, hC, H⟩ := exists_clusterCovariance_bound hc ha hrep heuc n m ψ φ
  let D := C * (A + B + 1) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let δ := min 1 ((ε / 2) / D)
  have hδ : 0 < δ := lt_min one_pos (div_pos (half_pos hε) hD)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hsmall : δ * D ≤ ε / 2 := (le_div_iff₀ hD).mp (min_le_right _ _)
  obtain ⟨P, hP, hp⟩ := hFapprox δ hδ
  obtain ⟨Q, hQ, hq⟩ := hGapprox δ hδ
  obtain ⟨R, hR, hPQ⟩ := tendsto_spatialAtInfinity_iff.mp (h.tendsto_span hP hQ) _ (half_pos hε)
  refine ⟨R, hR, fun v hv hsep t ht => ?_⟩
  have ht' : t = clusterTensor F G v := SchwartzMap.ext ht
  rw [ht']
  change ‖clusterCovariance M F G v‖ < ε
  have hPbound (x : Config 2 n) : ‖P x‖ ≤ (A + 1) * ∏ i, ψ (x i) := by
    have hnonneg : 0 ≤ ∏ i, ψ (x i) := Finset.prod_nonneg fun _ _ => hψ _
    calc
      _ ≤ ‖F x‖ + ‖F x - P x‖ := by
        simpa [norm_sub_rev, add_comm] using norm_add_le (P x - F x) (F x)
      _ ≤ A * _ + δ * _ := add_le_add (hFbound x) (hp x)
      _ ≤ (A + 1) * _ := by rw [add_mul]; gcongr
  have h₁ := H hδ.le hB (F-P) G hp hGbound v
  have h₂ := H (show 0 ≤ A+1 by positivity) hδ.le P (G-Q) hPbound hq v
  have herr : C * (δ * B) + C * ((A + 1) * δ) ≤ ε / 2 := by
    apply le_trans _ hsmall
    dsimp [D]
    nlinarith [hδ.le]
  rw [clusterCovariance_decompose M F P G Q v]
  apply (norm_add_le _ _).trans_lt
  have hs := (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans herr)
  have hmid : ‖clusterCovariance M P Q v‖ < ε / 2 := hPQ v hv hsep
  linarith

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
