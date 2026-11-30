module

public import NonzeroQFT.ContactControl
public import NonzeroQFT.ContactRotationCutoff
public import NonzeroQFT.ContactRotationGeometry
public import NonzeroQFT.ContactRotationProduct
public import NonzeroQFT.ContactRotationSeparated

/-! Remove a neighborhood of the coincidence diagonals before rotating, and control the
discarded mass of the original and pulled-back tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- Rotation identities on separated tests extend to all compact joint tests when the
distribution assigns uniformly vanishing mass to shrinking collision neighborhoods. -/
theorem SeparatedRotationInvariant.compact {M : MomentDistribution} (hrot : SeparatedRotationInvariant M)
    (hcontact : NoDiagonalMass M) (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (hdet : Q.det = 1) (f : Test 2 n)
    (hf : HasCompactSupport (f : Config 2 n → ℂ)) : M n (rotationTestCLM Q hQ f) = M n f := by
  let T := rotationTestCLM (n := n) Q hQ
  let L := rotationInverseBound Q hQ
  have hL : 1 ≤ L := one_le_rotationInverseBound Q hQ
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨r, _, hr⟩ := exists_closedBall_tsupport_test hf
  obtain ⟨s, _, hs⟩ := exists_closedBall_tsupport_test (hasCompactSupport_rotationTestCLM Q hQ hf)
  obtain ⟨R, hR⟩ := exists_nat_ge (max r s)
  let B := ‖f.toBoundedContinuousFunction‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hfB (x : Config 2 n) : ‖f x‖ ≤ B :=
    (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
  by_contra h
  let D := ‖M n (T f) - M n f‖
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let ε := D / (4 * B)
  have hε : 0 < ε := div_pos hD (by positivity)
  obtain ⟨δ, hδ, H⟩ := hcontact n R ε hε
  obtain ⟨g, hgc, hgsep, hnorm, hsup, hnear⟩ :=
    exists_compact_test_away_from_coincidences f hf (div_pos hδ hL₀)
  have hδ' : δ / L ≤ δ := div_le_self hδ.le hL
  have hleft : ‖M n (f - g)‖ ≤ ε * B := by
    apply H _ B hB.le (fun x => (hnorm x).trans (hfB x))
    intro x hx
    have hx' : x ∈ tsupport ((f-g) : Config 2 n → ℂ) := subset_closure hx
    have hbnd : ‖x‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hr (hsup hx')
    obtain ⟨i,j,hij,hijδ⟩ := hnear x hx
    exact ⟨fun i => (norm_le_pi_norm x i).trans (hbnd.trans ((le_max_left r s).trans hR)),
      i, j, hij, by simpa only [dist_eq_norm] using hijδ.trans hδ'⟩
  have hright : ‖M n (T (f - g))‖ ≤ ε * B := by
    apply H _ B hB.le (fun x => (hnorm (fun i => Q.mulVec (x i))).trans (hfB _))
    intro x hx
    let u : Config 2 n := fun i => Q.mulVec (x i)
    have he : (f-g) u ≠ 0 := hx
    have hfu : f u ≠ 0 := by
      intro hz
      exact (norm_pos_iff.mpr he).not_ge (by simpa [hz] using hnorm u)
    have hx' : x ∈ tsupport (T f : Config 2 n → ℂ) := subset_closure hfu
    have hbnd : ‖x‖ ≤ s := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hs hx'
    obtain ⟨i,j,hij,hu⟩ := hnear u he
    have hpair : ‖x i - x j‖ ≤ δ := calc
      _ ≤ L * ‖u i - u j‖ := norm_sub_le_rotationInverseBound_mul Q hQ _ _
      _ ≤ L * (δ / L) := mul_le_mul_of_nonneg_left hu hL₀.le
      _ = δ := by field_simp
    exact ⟨fun i => (norm_le_pi_norm x i).trans (hbnd.trans ((le_max_right r s).trans hR)),
      i, j, hij, by simpa only [dist_eq_norm] using hpair⟩
  have heq : M n (T g) = M n g := hrot n Q hQ hdet g hgc hgsep
  have hdiff : M n (T f) - M n f = M n (T (f - g)) - M n (f - g) := by
    rw [map_sub, map_sub, map_sub, heq]
    abel
  have herr : D ≤ ε * B + ε * B := by
    rw [show D = ‖M n (T (f-g)) - M n (f-g)‖ from congrArg norm hdiff]
    exact (norm_sub_le _ _).trans (add_le_add hright hleft)
  have hhalf : ε * B = D / 4 := by dsimp [ε]; field_simp
  linarith

/-- A contact-free joint distribution with separated rotation invariance gives the
rotation identity for all products of compact real smeared fields. -/
theorem SeparatedRotationInvariant.properRotationMoments {μ : FieldLaw} {M : MomentDistribution}
    (hrot : SeparatedRotationInvariant M) (hcontact : NoDiagonalMass M)
    (hm : RepresentsFieldMoments μ M) : ProperRotationMoments μ :=
  properRotationMoments_of_compactRotation hm (hrot.compact hcontact)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
