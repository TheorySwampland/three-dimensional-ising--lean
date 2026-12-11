module

public import NonGaussianQFT.Lattice
import NonzeroQFT.ContactKernel

/-! A uniform deficit in the fourth moment of the variance-normalized probe at
every mesh where the bubble sum is controlled by the squared susceptibility. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- The lattice weights already include the volume element and the field unit. -/
private def probeWeight (ν : CriticalState) (N : ℕ) (x : Site) : ℝ :=
  (normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3 *
    selectionProbe.test (latticePoint (N : ℝ)⁻¹ x)

private theorem probeWeight_nonneg (ν : CriticalState) (N : ℕ) (x : Site) :
    0 ≤ probeWeight ν N x :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity))
    (selectionProbe.nonnegative _)

/-- Pulling back the probe evaluation to spins leaves only the half-radius box. -/
private theorem probe_moment_eq_lattice (ν : CriticalState) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    mixedMoment (probeFieldLaw ν selectionProbe (N : ℝ)⁻¹)
        (fun _ : Fin k => selectionProbe.test) =
      ∫ σ, latticeObservable (box (N / 2)) (probeWeight ν N) σ ^ k ∂ν.val.toMeasure := by
  have ha : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hm : Measurable (normalizedMagnetization ν selectionProbe (N : ℝ)⁻¹) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  have hp : Continuous (fun ω : TemperedField => ω selectionProbe.test ^ k) :=
    (continuous_eval_const selectionProbe.test).pow k
  have hs (x : Site) (hx : x ∉ box (N / 2)) :
      selectionProbe.test (latticePoint (N : ℝ)⁻¹ x) = 0 :=
    not_ne_iff.mp fun h => hx (selectionProbe_lattice_support N hN x h)
  simp only [mixedMoment, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [probeFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hp.measurable.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  apply congrArg (fun t : ℝ => t ^ k)
  change (normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ *
    rawMagnetization (N : ℝ)⁻¹ σ selectionProbe.test = _
  rw [rawMagnetization_apply_eq_tsum ha, tsum_eq_sum (s := box (N / 2))
    (fun x hx => by rw [hs x hx, mul_zero]), Finset.mul_sum, latticeObservable]
  exact Finset.sum_congr rfl fun x _ => by unfold probeWeight; ring

private theorem probe_second_moment (ν : CriticalState) {N : ℕ} (hN : 0 < N) :
    mixedMoment (probeFieldLaw ν selectionProbe (N : ℝ)⁻¹)
      (fun _ : Fin 2 => selectionProbe.test) = 1 := by
  have hm := isMagnetizationAtMesh (inv_pos.mpr (Nat.cast_pos.mpr hN : 0 < (N : ℝ)))
  have hZ := (ν.selectionProbe_variance N hN hm).1
  have hv : (∫ σ, (rawMagnetization (N : ℝ)⁻¹ σ selectionProbe.test)^2 ∂ν.val.toMeasure) =
      normalization ν selectionProbe (N : ℝ)⁻¹ ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  simp only [mixedMoment, Fin.prod_univ_two]
  rw [probeFieldLaw_product_integral ν selectionProbe hm]
  simp only [← pow_two, hv, inv_mul_cancel₀ (pow_ne_zero 2 hZ.ne')]

/-- Summing a per-site bound cancels the inverse volume. -/
private theorem probe_sum_le {N : ℕ} (hN : 2 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    {f : Site → ℝ} (hf : ∀ x ∈ box (N / 2), f x ≤ D / (N : ℝ)^3) :
    ∑ x ∈ box (N / 2), f x ≤ 27 * D := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : ((box (N / 2)).card : ℝ) ≤ 27 * (N : ℝ)^3 := by
    have h := card_box_mul_le 1 (N / 2) (by omega)
    norm_num at h
    exact h.trans (by gcongr; exact Nat.div_le_self _ _)
  calc
    _ ≤ ∑ _x ∈ box (N / 2), D / (N : ℝ)^3 := Finset.sum_le_sum hf
    _ = ((box (N / 2)).card : ℝ) * (D / (N : ℝ)^3) := by simp
    _ ≤ (27 * (N : ℝ)^3) * (D / (N : ℝ)^3) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

/-- The square mass of the probe weights costs at most one inverse susceptibility. -/
private theorem probeWeight_sq_sum_mul_le (ν : CriticalState) {N : ℕ} (hN : 2 ≤ N)
    {K : ℝ} (hK : 0 < K) (hχ : ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N ≤
      K * normalization ν selectionProbe (N : ℝ)⁻¹ ^ 2) :
    (∑ x ∈ box (N / 2), probeWeight ν N x ^ 2) * boxSusceptibility ν N ≤ 27 * K := by
  have hχ₀ : 0 ≤ boxSusceptibility ν N :=
    Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  rw [Finset.sum_mul]
  refine probe_sum_le hN hK.le fun x _ => ?_
  rw [probeWeight, mul_pow]
  refine le_trans ?_ (contactKernel_susceptibility_bound (by omega) hχ)
  apply mul_le_mul_of_nonneg_right _ hχ₀
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (selectionProbe.nonnegative _) (selectionProbe_le_one _))

/-- For each base site, the displacement map injects the other sites into the
box on which the bubble estimate is assumed. -/
private theorem probe_pair_bubble_le (ν : CriticalState) {N : ℕ} (hN : 2 ≤ N)
    {C : ℝ} (hC : 0 < C) (hb : (∑ x ∈ box N, spinCorrelation ν x ^ 2) ≤
      C * boxSusceptibility ν N ^ 2 / (N : ℝ)^3) :
    (∑ x ∈ box (N / 2), ∑ y ∈ box (N / 2), spinCorrelation ν (y - x) ^ 2) ≤
      27 * (C * boxSusceptibility ν N ^ 2) := by
  classical
  refine probe_sum_le hN (by positivity) fun x hx => ?_
  refine le_trans ?_ hb
  rw [← Finset.sum_image (f := fun z => spinCorrelation ν z ^ 2) (g := fun y => y - x)
    (s := box (N / 2)) (by intro i _ j _ h; simpa using h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => sq_nonneg _)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at hx hy ⊢
  intro i
  have := hx i
  have := hy i
  omega

/-- A uniform bubble bound yields a strictly positive fourth-moment deficit
for the same smooth probe that fixes the field units. -/
theorem HasFourthCumulantBound.exists_probe_deficit {ν : CriticalState}
    (h : HasFourthCumulantBound ν) {C : ℝ} (hC : 0 < C) :
    ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ x ∈ box N, spinCorrelation ν x ^ 2) ≤ C * boxSusceptibility ν N ^ 2 / (N : ℝ)^3 →
      let μ := probeFieldLaw ν selectionProbe (N : ℝ)⁻¹
      mixedMoment μ (fun _ : Fin 4 => selectionProbe.test) ≤
        3 * mixedMoment μ (fun _ : Fin 2 => selectionProbe.test) ^ 2 - d := by
  obtain ⟨K, hK, hnorm⟩ := ν.exists_susceptibility_le_normalization_sq 1
  let M := 9 * 27 * C * (27 * K)^2
  have hM : 0 < M := by unfold M; positivity
  refine ⟨1 / M, by positivity, ?_⟩
  intro N hN hb μ
  have hn : 0 < N := by omega
  let χ := boxSusceptibility ν N
  let A := ∑ x ∈ box (N / 2), probeWeight ν N x ^ 2
  let B := ∑ x ∈ box (N / 2), ∑ y ∈ box (N / 2), spinCorrelation ν (y - x) ^ 2
  let D := 3 * mixedMoment μ (fun _ : Fin 2 => selectionProbe.test) ^ 2 -
    mixedMoment μ (fun _ : Fin 4 => selectionProbe.test)
  have hχ : 0 ≤ χ := Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAχ : A * χ ≤ 27 * K :=
    probeWeight_sq_sum_mul_le ν hN hK (by simpa only [one_mul] using hnorm N hn)
  have hcoeff : 9 * A^2 * B ≤ M := by
    calc
      _ ≤ 9 * A^2 * (27 * (C * χ^2)) :=
        mul_le_mul_of_nonneg_left (probe_pair_bubble_le ν hN hC hb) (by positivity)
      _ = 9 * 27 * C * (A * χ)^2 := by ring
      _ ≤ M := by unfold M; gcongr
  have hbound : 1 ≤ 9 * A^2 * B * D := by
    have hlat := h (box (N / 2)) (probeWeight ν N) (fun x _ => probeWeight_nonneg ν N x)
    dsimp only at hlat
    rw [← probe_moment_eq_lattice ν hn 2, ← probe_moment_eq_lattice ν hn 4] at hlat
    calc
      1 = mixedMoment μ (fun _ : Fin 2 => selectionProbe.test) ^ 4 := by
        rw [show mixedMoment μ _ = 1 from probe_second_moment ν hn, one_pow]
      _ ≤ _ := hlat
  have hD : 0 < D := pos_of_mul_pos_right (zero_lt_one.trans_le hbound) (by positivity)
  exact le_sub_comm.mpr ((div_le_iff₀' hM).mpr
    (hbound.trans (mul_le_mul_of_nonneg_right hcoeff hD.le)))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
