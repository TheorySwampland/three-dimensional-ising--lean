module

public import PositiveFourth.Window
public import NonGaussianQFT.Lattice
import NonzeroQFT.ContactKernel

/-! The coefficient in the weighted current bound is bounded on a window.
The factor from the number of sites cancels the volume in each row estimate. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

namespace SmallWindow

variable {p : NormalizationProbe} {ν : CriticalState} {N : ℕ} {S : Finset Site}

/-- Include the cell volume and the fixed normalization, even when testing
against a window far from the support of the normalization probe. -/
private def weight (ν : CriticalState) (p : NormalizationProbe) (N : ℕ) (x : Site) : ℝ :=
  (normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3 *
    p.test (latticePoint (N : ℝ)⁻¹ x)

private theorem moment_eq (ν : CriticalState) (hN : 0 < N)
    (hs : ∀ x ∉ S, p.test (latticePoint (N : ℝ)⁻¹ x) = 0) (k : ℕ) :
    mixedMoment (probeFieldLaw ν selectionProbe (N : ℝ)⁻¹) (fun _ : Fin k => p.test) =
      ∫ σ, latticeObservable S (weight ν p N) σ ^ k ∂ν.val.toMeasure := by
  have ha := inv_pos.mpr (Nat.cast_pos.mpr hN : 0 < (N : ℝ))
  have hm : Measurable (normalizedMagnetization ν selectionProbe (N : ℝ)⁻¹) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  have hp : Continuous (fun ω : TemperedField => ω p.test ^ k) :=
    (continuous_eval_const p.test).pow k
  simp only [mixedMoment, Fin.prod_const]
  rw [probeFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hp.measurable.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  apply congrArg (fun t : ℝ => t ^ k)
  change (normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ *
    rawMagnetization (N : ℝ)⁻¹ σ p.test = _
  rw [rawMagnetization_apply_eq_tsum ha, tsum_eq_sum (s := S)
    (fun x hx => by rw [hs x hx, mul_zero]), Finset.mul_sum, latticeObservable]
  exact Finset.sum_congr rfl fun _ _ => by unfold weight; ring

private theorem sum_le (hN : 0 < N) (hd : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ box N)
    {D : ℝ} (hD : 0 ≤ D) {u : Site → ℝ} (hu : ∀ x ∈ S, u x ≤ D / (N : ℝ)^3) :
    ∑ x ∈ S, u x ≤ 27 * D := by
  classical
  have hc : S.card ≤ (box N).card := by
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    exact Finset.card_le_card_of_injOn (fun y => y - x) (fun y hy => hd x hx y hy)
      (by intro i _ j _ h; simpa using h)
  have hc' : (S.card : ℝ) ≤ 27 * (N : ℝ)^3 := by
    refine le_trans (Nat.cast_le.mpr hc) ?_
    have h := card_box_mul_le 1 N hN
    norm_num at h
    exact h
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    _ ≤ ∑ _x ∈ S, D / (N : ℝ)^3 := Finset.sum_le_sum hu
    _ = (S.card : ℝ) * (D / (N : ℝ)^3) := by simp
    _ ≤ (27 * (N : ℝ)^3) * (D / (N : ℝ)^3) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by field_simp

private theorem weight_bound (hw : SmallWindow p) (hN : 0 < N)
    (hd : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ box N) {K : ℝ} (hK : 0 < K)
    (hnorm : ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N ≤
      K * (normalization ν selectionProbe (N : ℝ)⁻¹)^2) :
    (∑ x ∈ S, weight ν p N x ^ 2) * boxSusceptibility ν N ≤ 27 * K := by
  rw [Finset.sum_mul]
  refine sum_le hN hd hK.le fun x _ => ?_
  rw [weight, mul_pow]
  refine le_trans ?_ (contactKernel_susceptibility_bound hN hnorm)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun z _ => ν.spinCorrelation_nonneg z)
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (p.nonnegative _) (hw.le_one _))

private theorem pair_bound (hN : 0 < N) (hd : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ box N)
    {C : ℝ} (hC : 0 < C) (hb : (∑ x ∈ box N, spinCorrelation ν x ^ 2) ≤
      C * boxSusceptibility ν N ^ 2 / (N : ℝ)^3) :
    (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y-x) ^ 2) ≤
      27 * (C * boxSusceptibility ν N ^ 2) := by
  classical
  refine sum_le hN hd (by positivity) fun x hx => ?_
  refine le_trans ?_ hb
  rw [← Finset.sum_image (f := fun z => spinCorrelation ν z ^ 2) (g := fun y => y - x)
    (s := S) (by intro i _ j _ h; simpa using h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact hd x hx y hy

/-- Division-free control of the fourth deficit whenever the window has
positive variance on the mesh. Positivity is only needed eventually. -/
theorem variance_pow_four_le (hw : SmallWindow p) (h : HasFourthCumulantBound ν)
    (hN : 0 < N) {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hnorm : ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N ≤
      K * (normalization ν selectionProbe (N : ℝ)⁻¹)^2)
    (hb : (∑ x ∈ box N, spinCorrelation ν x ^ 2) ≤ C * boxSusceptibility ν N ^ 2 / (N : ℝ)^3) :
    let η := probeFieldLaw ν selectionProbe (N : ℝ)⁻¹
    let V := mixedMoment η (fun _ : Fin 2 => p.test)
    0 < V → V^4 ≤ 9 * 27 * C * (27 * K)^2 *
      (3 * V^2 - mixedMoment η (fun _ : Fin 4 => p.test)) := by
  intro η V hV
  obtain ⟨S, hs, hd⟩ := hw.lattice_support hN
  let A := ∑ x ∈ S, weight ν p N x ^ 2
  let B := ∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y-x) ^ 2
  let D := 3 * V^2 - mixedMoment η (fun _ : Fin 4 => p.test)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hχ : 0 ≤ boxSusceptibility ν N := Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  have hcoef : 9 * A^2 * B ≤ 9 * 27 * C * (27 * K)^2 := by
    calc
      _ ≤ 9 * A^2 * (27 * (C * boxSusceptibility ν N ^ 2)) :=
        mul_le_mul_of_nonneg_left (pair_bound hN hd hC hb) (by positivity)
      _ = 9 * 27 * C * (A * boxSusceptibility ν N)^2 := by ring
      _ ≤ _ := by
        have hAK : A * boxSusceptibility ν N ≤ 27 * K := hw.weight_bound hN hd hK hnorm
        gcongr
  have hlat : V^4 ≤ 9 * A^2 * B * D := by
    have hpos (x) (_ : x ∈ S) : 0 ≤ weight ν p N x :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity))
        (p.nonnegative _)
    have hl := h S _ hpos
    dsimp only at hl
    rw [← moment_eq ν hN hs 2, ← moment_eq ν hN hs 4] at hl
    exact hl
  have hD : 0 < D := pos_of_mul_pos_right ((pow_pos hV 4).trans_le hlat) (by positivity)
  exact hlat.trans (mul_le_mul_of_nonneg_right hcoef hD.le)

end SmallWindow
end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
