module

public import NonzeroQFT.SelectionInfrared
public import NonzeroQFT.SelectionTranslateSupport

/-! Covariances of compact test weights separated by a large physical translation. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory
open scoped BigOperators

/-- The finite cross covariance of the absolute source weights in probe units. -/
def absoluteCrossCovariance (ν : CriticalState) (N : ℕ) (f g : RealTest)
    (v : Point 2) (A B : Finset Site) : ℝ :=
  let a := (N : ℝ)⁻¹
  ((normalization ν selectionProbe a)⁻¹ * a^3)^2 *
    ∑ x ∈ A, ∑ y ∈ B, |f (latticePoint a x)| * |g (latticePoint a y - v)| *
      spinCorrelation ν (y - x)

private theorem crossCovariance_le_of_site_bound (ν : CriticalState) (N : ℕ)
    (f g : RealTest) (v : Point 2) (A B F H : Finset Site)
    (hF : ∀ x ∉ F, f (latticePoint (N : ℝ)⁻¹ x) = 0)
    (hH : ∀ y ∉ H, g (latticePoint (N : ℝ)⁻¹ y - v) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hpoint : ∀ x ∈ F, ∀ y ∈ H,
      f (latticePoint (N : ℝ)⁻¹ x) ≠ 0 → g (latticePoint (N : ℝ)⁻¹ y - v) ≠ 0 →
      |f (latticePoint (N : ℝ)⁻¹ x)| * |g (latticePoint (N : ℝ)⁻¹ y - v)| *
        (((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3)^2 *
          spinCorrelation ν (y - x)) ≤ C) :
    absoluteCrossCovariance ν N f g v A B ≤ (F.card : ℝ) * H.card * C := by
  classical
  let a := (N : ℝ)⁻¹
  let scale := ((normalization ν selectionProbe a)⁻¹ * a^3)^2
  let term (x y : Site) := |f (latticePoint a x)| * |g (latticePoint a y - v)| *
    (scale * spinCorrelation ν (y - x))
  have hzero (x y : Site) (hu : x ∉ F ∨ y ∉ H) : term x y = 0 := by
    rcases hu with hx | hy
    · simp [term, a, hF x hx]
    · simp [term, a, hH y hy]
  have hbound (x : Site) (hx : x ∈ F) (y : Site) (hy : y ∈ H) : term x y ≤ C := by
    by_cases hfx : f (latticePoint a x) = 0
    · simpa only [term, hfx, abs_zero, zero_mul] using hC
    by_cases hgy : g (latticePoint a y - v) = 0
    · simpa only [term, hgy, abs_zero, mul_zero, zero_mul] using hC
    exact hpoint x hx y hy hfx hgy
  have hrepr : absoluteCrossCovariance ν N f g v A B = ∑ x ∈ A, ∑ y ∈ B, term x y := by
    unfold absoluteCrossCovariance
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      dsimp [term, scale, a]
      ring
  rw [hrepr]
  have hrow (x : Site) (hx : x ∈ F) : (∑ y ∈ B, term x y) ≤ (H.card : ℝ) * C := by
    calc
      _ = ∑ y ∈ B ∩ H, term x y := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro y hy hout
        exact hzero x y (.inr fun hh => hout (Finset.mem_inter.mpr ⟨hy, hh⟩))
      _ ≤ ∑ _y ∈ B ∩ H, C := Finset.sum_le_sum
        (fun y hy => hbound x hx y (Finset.mem_inter.mp hy).2)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) hC
  calc
    _ = ∑ x ∈ A ∩ F, ∑ y ∈ B, term x y := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro x hx hout
      exact Finset.sum_eq_zero fun y _ => hzero x y (.inl fun hh => hout (Finset.mem_inter.mpr ⟨hx, hh⟩))
    _ ≤ ∑ _x ∈ A ∩ F, (H.card : ℝ) * C :=
      Finset.sum_le_sum fun x hx => hrow x (Finset.mem_inter.mp hx).2
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
        (mul_nonneg (Nat.cast_nonneg _) hC)

/-- A uniform pointwise kernel bound on the given mesh controls the cross covariance
of two compact smearings for every finite source cutoff and large physical displacement. -/
theorem absoluteCrossCovariance_le_of_pointwiseDecay (ν : CriticalState) {D : ℝ}
    (hD : 0 < D) {f g : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, 0 < N →
      SelectionFarPointwiseBound ν D N →
      ∀ v : Point 2, R ≤ ‖v‖ → ∀ A B : Finset Site,
        absoluteCrossCovariance ν N f g v A B ≤ C / ‖v‖ := by
  obtain ⟨Cf, hCf, hF⟩ := exists_translated_lattice_support hf
  obtain ⟨Cg, hCg, hH⟩ := exists_translated_lattice_support hg
  obtain ⟨R, hR, hsep⟩ := exists_translated_lattice_separation hf hg
  let Fm : ℝ := ‖f.toBoundedContinuousFunction‖ + 1
  let Gm : ℝ := ‖g.toBoundedContinuousFunction‖ + 1
  have hf₀ : 0 < Fm := by dsimp [Fm]; positivity
  have hg₀ : 0 < Gm := by dsimp [Gm]; positivity
  have hf' (x : Point 2) : |f x| ≤ Fm :=
    (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
  have hg' (x : Point 2) : |g x| ≤ Gm :=
    (g.toBoundedContinuousFunction.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨Cf * Cg * (Fm * Gm) * (2 * D), by positivity, R, hR, ?_⟩
  intro N hN hkernel v hv A B
  have hnr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hv₀ := hR.trans_le hv
  obtain ⟨F, hcountF, hzeroF⟩ := hF N hN 0
  obtain ⟨H, hcountH, hzeroH⟩ := hH N hN v
  simp only [sub_zero] at hzeroF
  let a := (N : ℝ)⁻¹
  let c := Fm * Gm * (2 * D * a^6 / ‖v‖)
  have hc : 0 ≤ c := by dsimp [c, a]; positivity
  have hs := crossCovariance_le_of_site_bound ν N f g v A B F H hzeroF hzeroH hc
  refine (hs ?_).trans ?_
  · intro x _ y _ hx hy
    obtain ⟨hr, hfar⟩ := hsep N hN v hv x y hx hy
    have hscale := hkernel (y-x) hr
    have hdist : 0 < (latticeRadius (y-x) : ℝ) / (N : ℝ) :=
      (half_pos hv₀).trans_le hfar
    have hdecay : D * a^6 / ((latticeRadius (y-x) : ℝ) / (N : ℝ)) ≤ 2 * D * a^6 / ‖v‖ := by
      calc
        _ ≤ D * a^6 / (‖v‖ / 2) :=
          div_le_div_of_nonneg_left (by dsimp [a]; positivity) (half_pos hv₀) hfar
        _ = _ := by ring
    exact mul_le_mul
      (mul_le_mul (hf' _) (hg' _) (abs_nonneg _) hf₀.le)
      (hscale.trans hdecay)
      (mul_nonneg (sq_nonneg _) (ν.spinCorrelation_nonneg _))
      (mul_nonneg hf₀.le hg₀.le)
  · calc
      _ ≤ (Cf * (N : ℝ)^3) * (Cg * (N : ℝ)^3) * c :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcountF hcountH
          (Nat.cast_nonneg _) (mul_nonneg hCf.le (pow_nonneg hnr.le _))) hc
      _ = _ := by
        dsimp [c, a]
        field_simp [hnr.ne', hv₀.ne']

/-- Uniform decay of the cross covariance of two compact smearings under the box
average and sliding infrared bounds, as in equation (2.6) of the clustering manuscript. -/
theorem absoluteCrossCovariance_le_of_boxAverage (ν : CriticalState) (m : HasBoxAverageBound ν)
    (hIR : SelectionSlidingInfrared ν) {f g : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, 32 ≤ N →
      ∀ v : Point 2, R ≤ ‖v‖ → ∀ A B : Finset Site,
        absoluteCrossCovariance ν N f g v A B ≤ C / ‖v‖ := by
  obtain ⟨D, hD, hkernel⟩ := selectionProbe_pointwise_decay_of_boxAverage m hIR
  obtain ⟨C, hC, R, hR, hcov⟩ := absoluteCrossCovariance_le_of_pointwiseDecay ν hD hf hg
  exact ⟨C, hC, R, hR, fun N hn => hcov N (by omega) (hkernel N hn)⟩

/-- The exact MMS comparison is one source of the required box average. -/
theorem absoluteCrossCovariance_le_of_separation (ν : CriticalState) (m : SelectionMMS ν)
    (hIR : SelectionSlidingInfrared ν) {f g : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, 32 ≤ N →
      ∀ v : Point 2, R ≤ ‖v‖ → ∀ A B : Finset Site,
        absoluteCrossCovariance ν N f g v A B ≤ C / ‖v‖ :=
  absoluteCrossCovariance_le_of_boxAverage ν (m.boxAverage ν.spinCorrelation_nonneg) hIR hf hg

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
