module

public import NonzeroQFT.OSClip
public import NonzeroQFT.SelectionCrossCovariance
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionAssociation
import NonzeroQFT.SelectionCovarianceFKG

/-! Separation estimates for products of clipped cutoff field evaluations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped BigOperators Topology

private theorem abs_prod_sub_prod_le {B : ℝ} (hB : 0 ≤ B) (n : ℕ)
    (u v : Fin n → ℝ) (hu : ∀ i, |u i| ≤ B) (hv : ∀ i, |v i| ≤ B) :
    |(∏ i, u i) - ∏ i, v i| ≤ B ^ (n - 1) * ∑ i, |u i - v i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Fin.prod_univ_succ u, Fin.prod_univ_succ v, Fin.sum_univ_succ]
      let U := ∏ i : Fin (n + 1), u i.succ
      let V := ∏ i : Fin (n + 1), v i.succ
      let e := ∑ i : Fin (n + 1), |u i.succ - v i.succ|
      have htail : |U - V| ≤ B ^ n * e :=
        ih (fun i => u i.succ) (fun i => v i.succ) (fun i => hu i.succ) (fun i => hv i.succ)
      have hV : |V| ≤ B ^ (n + 1) := by
        dsimp only [V]
        rw [Finset.abs_prod, ← Fin.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hv i.succ)
      change |u 0 * U - v 0 * V| ≤ B ^ (n + 1) * (|u 0 - v 0| + e)
      calc
        _ = |u 0 * (U - V) + (u 0 - v 0) * V| := by congr 1; ring
        _ ≤ |u 0| * |U - V| + |u 0 - v 0| * |V| := by
          simpa only [abs_mul] using abs_add_le (u 0 * (U - V)) ((u 0 - v 0) * V)
        _ ≤ B * (B ^ n * e) + |u 0 - v 0| * B ^ (n + 1) :=
          add_le_add (mul_le_mul (hu 0) htail (abs_nonneg _) hB)
            (mul_le_mul_of_nonneg_left hV (abs_nonneg _))
        _ = _ := by rw [pow_succ]; ring

private def finiteClippedProduct {n : ℕ} {ι : Type*} [Fintype ι] (B : ℝ)
    (w : Fin n → ι → ℝ) (σ : ι → Bool) : ℝ :=
  ∏ i, cutoffClip B (∑ x, w i x * (if σ x then 1 else -1))

private theorem finiteClippedProduct_oscillation {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {B : ℝ} (hB : 0 ≤ B)
    (w : Fin n → ι → ℝ) (σ : ι → Bool) (x : ι) :
    |finiteClippedProduct B w (Function.update σ x true) -
      finiteClippedProduct B w (Function.update σ x false)| ≤
      2 * (B ^ (n - 1) * ∑ i, |w i x|) := by
  let F (b : Bool) (i : Fin n) : ℝ :=
    ∑ y, w i y * (if Function.update σ x b y then 1 else -1)
  have hdiff (i : Fin n) : F true i - F false i = 2 * w i x := by
    unfold F
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · simp only [Function.update_self, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
        sub_neg_eq_add]
      ring
    · intro y _ hy
      simp [Function.update_of_ne hy]
    · simp
  apply (abs_prod_sub_prod_le hB n (fun i => cutoffClip B (F true i))
    (fun i => cutoffClip B (F false i)) (fun _ => abs_cutoffClip_le hB _)
    (fun _ => abs_cutoffClip_le hB _)).trans
  calc
    _ ≤ B ^ (n - 1) * ∑ i, 2 * |w i x| := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
      apply Finset.sum_le_sum
      intro i _
      apply (abs_cutoffClip_sub_le B _ _).trans
      rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem exists_common_sample_support {N : ℕ} (hN : 0 < N) (v : Point 2)
    {n m : ℕ} (f : Fin n → RealTest) (g : Fin m → RealTest)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hg : ∀ i, HasCompactSupport (g i : Point 2 → ℝ)) :
    ∃ S : Finset Site, (∀ x ∉ S, ∀ i, f i (latticePoint (N : ℝ)⁻¹ x) = 0) ∧
      (∀ x ∉ S, ∀ i, (g i).compSubConstCLM ℝ v (latticePoint (N : ℝ)⁻¹ x) = 0) := by
  classical
  choose _ _ findF using fun i => exists_translated_lattice_support (hf i)
  choose _ _ findG using fun i => exists_translated_lattice_support (hg i)
  choose F _ hF using fun i => findF i N hN 0
  choose G _ hG using fun i => findG i N hN v
  let S := Finset.univ.biUnion F ∪ Finset.univ.biUnion G
  refine ⟨S, fun x hx i => ?_, fun x hx i => ?_⟩
  · simpa only [sub_zero] using hF i x
      (fun h => hx (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)))
  · simpa only [SchwartzMap.compSubConstCLM_apply] using hG i x
      (fun h => hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)))

private theorem normalizedMagnetization_eq_sum {a : ℝ} (ha : 0 < a)
    (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (σ : SpinConfiguration) (f : RealTest) (S : Finset Site)
    (hS : ∀ x ∉ S, f (latticePoint a x) = 0) :
    normalizedMagnetization ν p a σ f =
      ∑ x : ↥S, ((normalization ν p a)⁻¹ * a ^ 3) * f (latticePoint a x.val) * spinValue σ x.val := by
  have hzero (x : Site) (hx : x ∉ S) : (a ^ 3 * spinValue σ x) * f (latticePoint a x) = 0 :=
    mul_eq_zero_of_right _ (hS x hx)
  change (normalization ν p a)⁻¹ * rawMagnetization a σ f = _
  rw [rawMagnetization_apply_eq_tsum ha, tsum_eq_sum hzero, Finset.mul_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem finiteClippedProduct_eq_field {a : ℝ} (ha : 0 < a)
    (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    {n : ℕ} (B : ℝ) (f : Fin n → RealTest) (S : Finset Site)
    (hS : ∀ x ∉ S, ∀ i, f i (latticePoint a x) = 0) (σ : SpinConfiguration) :
    finiteClippedProduct B
      (fun i (x : ↥S) => ((normalization ν p a)⁻¹ * a ^ 3) * f i (latticePoint a x.val))
      (fun x => σ x.val) = clippedFieldProduct B f (normalizedMagnetization ν p a σ) := by
  unfold finiteClippedProduct clippedFieldProduct
  exact Finset.prod_congr rfl fun i _ =>
    congrArg (cutoffClip B) (normalizedMagnetization_eq_sum ha ν p σ (f i) S
      (fun x hx => hS x hx i)).symm

private theorem sum_family_cross {n m : ℕ} (ν : CriticalState) (N : ℕ)
    (f : Fin n → RealTest) (g : Fin m → RealTest) (v : Point 2) (S : Finset Site)
    (B : ℝ) :
    let a := (N : ℝ)⁻¹
    let c := (normalization ν selectionProbe a)⁻¹ * a ^ 3
    let U (x : ↥S) := B ^ (n - 1) * ∑ i, |c * f i (latticePoint a x.val)|
    let V (y : ↥S) := B ^ (m - 1) * ∑ j, |c * g j (latticePoint a y.val - v)|
    (∑ x : ↥S, ∑ y : ↥S, U x * V y * spinCorrelation ν (y.val - x.val)) =
      (B ^ (n - 1) * B ^ (m - 1)) * ∑ i, ∑ j, absoluteCrossCovariance ν N (f i) (g j) v S S := by
  let a := (N : ℝ)⁻¹
  let c := (normalization ν selectionProbe a)⁻¹ * a ^ 3
  let L (i : Fin n) (x : ↥S) := B ^ (n - 1) * |c * f i (latticePoint a x.val)|
  let R (j : Fin m) (y : ↥S) := B ^ (m - 1) * |c * g j (latticePoint a y.val - v)|
  let T (i : Fin n) (j : Fin m) (x y : ↥S) := L i x * R j y * spinCorrelation ν (y.val - x.val)
  change (∑ x : ↥S, ∑ y : ↥S,
    (B ^ (n - 1) * ∑ i, |c * f i (latticePoint a x.val)|) *
      (B ^ (m - 1) * ∑ j, |c * g j (latticePoint a y.val - v)|) *
      spinCorrelation ν (y.val - x.val)) = _
  calc
    _ = ∑ x : ↥S, ∑ y : ↥S, (∑ i, L i x) * (∑ j, R j y) *
        spinCorrelation ν (y.val - x.val) := by simp [L, R, Finset.mul_sum]
    _ = ∑ x : ↥S, ∑ y : ↥S, ∑ i, ∑ j, T i j x y := by
      simp_rw [T, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x : ↥S, ∑ i, ∑ y : ↥S, ∑ j, T i j x y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ x : ↥S, ∑ y : ↥S, ∑ j, T i j x y := Finset.sum_comm
    _ = ∑ i, ∑ x : ↥S, ∑ j, ∑ y : ↥S, T i j x y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x : ↥S, ∑ y : ↥S, T i j x y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold absoluteCrossCovariance
      simp only [← Finset.sum_coe_sort S, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [T, L, R, abs_mul]
      rw [← sq_abs c]
      ring

private theorem abs_clippedMomentCovariance_cutoff_le_cross
    (ν : CriticalState) {N : ℕ} (hN : 0 < N) {n m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (f : Fin n → RealTest) (g : Fin m → RealTest) (v : Point 2)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hg : ∀ j, HasCompactSupport (g j : Point 2 → ℝ)) :
    ∃ S : Finset Site,
      |clippedMomentCovariance (probeFieldLaw ν.val selectionProbe (N : ℝ)⁻¹) B f g v| ≤
        (B ^ (n - 1) * B ^ (m - 1)) * ∑ i, ∑ j, absoluteCrossCovariance ν N (f i) (g j) v S S := by
  classical
  let a := (N : ℝ)⁻¹
  let c := (normalization ν selectionProbe a)⁻¹ * a ^ 3
  let gv (j : Fin m) := (g j).compSubConstCLM ℝ v
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr hN)
  obtain ⟨S, hSf, hSg⟩ := exists_common_sample_support hN v f g hf hg
  let wf (i : Fin n) (x : ↥S) := c * f i (latticePoint a x.val)
  let wg (j : Fin m) (x : ↥S) := c * gv j (latticePoint a x.val)
  let F := finiteClippedProduct B wf
  let G := finiteClippedProduct B wg
  let U (x : ↥S) := B ^ (n - 1) * ∑ i, |wf i x|
  let V (x : ↥S) := B ^ (m - 1) * ∑ j, |wg j x|
  have hF (σ : SpinConfiguration) : F (fun x => σ x.val) =
      clippedFieldProduct B f (normalizedMagnetization ν.val selectionProbe a σ) :=
    finiteClippedProduct_eq_field ha ν.val selectionProbe B f S hSf σ
  have hG (σ : SpinConfiguration) : G (fun x => σ x.val) =
      clippedFieldProduct B gv (normalizedMagnetization ν.val selectionProbe a σ) :=
    finiteClippedProduct_eq_field ha ν.val selectionProbe B gv S hSg σ
  have hmeas : Measurable (normalizedMagnetization ν.val selectionProbe a) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  have hcf := continuous_clippedFieldProduct B f
  have hcg := continuous_clippedFieldProduct B gv
  have hcprod : Continuous (fun ω => clippedFieldProduct B f ω * clippedFieldProduct B gv ω) :=
    hcf.mul hcg
  have hcov : clippedMomentCovariance (probeFieldLaw ν.val selectionProbe a) B f g v =
      cylinderCovariance ν.val F G := by
    unfold clippedMomentCovariance probeFieldLaw cylinderCovariance spinCovariance
    dsimp only
    rw [ProbabilityMeasure.toMeasure_map, integral_map hmeas.aemeasurable
      hcprod.measurable.aestronglyMeasurable,
      integral_map hmeas.aemeasurable hcf.measurable.aestronglyMeasurable,
      integral_map hmeas.aemeasurable hcg.measurable.aestronglyMeasurable]
    simp_rw [hF, hG]
  refine ⟨S, ?_⟩
  change |clippedMomentCovariance (probeFieldLaw ν.val selectionProbe a) B f g v| ≤ _
  rw [hcov]
  apply (ν.abs_covariance_le_oscillations ν.spinPositiveAssociation S F G U V
    (finiteClippedProduct_oscillation hB wf) (finiteClippedProduct_oscillation hB wg)).trans
  simpa only [U, V, wf, wg, gv, SchwartzMap.compSubConstCLM_apply, a, c] using
    (sum_family_cross ν N f g v S B).le

private theorem abs_clippedMomentCovariance_cutoff_le_of_pointwiseDecay
    (ν : CriticalState) {D : ℝ} (hD : 0 < D)
    {n m : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : Fin n → RealTest) (g : Fin m → RealTest)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hg : ∀ i, HasCompactSupport (g i : Point 2 → ℝ)) :
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ v : Point 2, v 0 = 0 →
      R ^ 2 < ∑ i : Fin 2, v i.succ ^ 2 → ∀ N : ℕ, 0 < N →
      SelectionFarPointwiseBound ν D N →
      |clippedMomentCovariance (probeFieldLaw ν.val selectionProbe (N : ℝ)⁻¹) B f g v| ≤ ε := by
  intro ε hε
  choose C hC R hR hpair using fun i j =>
    absoluteCrossCovariance_le_of_pointwiseDecay ν hD (hf i) (hg j)
  let power := B ^ (n - 1) * B ^ (m - 1)
  let Ctotal := power * ∑ i, ∑ j, C i j
  let Rtotal := 1 + ∑ i, ∑ j, R i j
  let K := max Rtotal (Ctotal / ε)
  have hRtotal : 0 < Rtotal :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hR i j).le)
  have hK : 0 < K := hRtotal.trans_le (le_max_left _ _)
  have hRij (i : Fin n) (j : Fin m) : R i j ≤ K := by
    have hrow : R i j ≤ ∑ t, R i t :=
      Finset.single_le_sum (fun t _ => (hR i t).le) (Finset.mem_univ j)
    have htot : (∑ t, R i t) ≤ ∑ k, ∑ t, R k t :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun t _ => (hR k t).le) (Finset.mem_univ i)
    exact (hrow.trans htot).trans
      ((le_add_of_nonneg_left zero_le_one : (∑ k, ∑ t, R k t) ≤ Rtotal).trans (le_max_left _ _))
  refine ⟨2 * K, by positivity, fun v _ hv N hN hkernel => ?_⟩
  have hnorm : K < ‖v‖ := by
    by_contra! hle
    have hsum : (∑ i : Fin 2, v i.succ ^ 2) ≤ 2 * K ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin 2, K ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi : |v i.succ| ≤ K :=
            (Real.norm_eq_abs _ ▸ norm_le_pi_norm v i.succ).trans hle
          rw [← sq_abs (v i.succ)]
          exact pow_le_pow_left₀ (abs_nonneg _) hi _
        _ = _ := by simp [two_mul]
    nlinarith [sq_nonneg K]
  have hnorm₀ : 0 < ‖v‖ := hK.trans hnorm
  obtain ⟨S, hcross⟩ := abs_clippedMomentCovariance_cutoff_le_cross ν hN hB f g v hf hg
  calc
    _ ≤ power * ∑ i, ∑ j, absoluteCrossCovariance ν N (f i) (g j) v S S := hcross
    _ ≤ power * ∑ i, ∑ j, C i j / ‖v‖ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [power]; positivity)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        hpair i j N hN hkernel v ((hRij i j).trans hnorm.le) S S
    _ = Ctotal / ‖v‖ := by simp [Ctotal, Finset.sum_div, mul_div_assoc]
    _ ≤ ε := by
      apply (div_le_iff₀ hnorm₀).mpr
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp ((le_max_right Rtotal (Ctotal / ε)).trans hnorm.le)

/-- Finite families of compact smearings have small clipped product covariance at large
spatial separation, uniformly on sufficiently fine inverse-integer meshes. -/
theorem abs_clippedMomentCovariance_cutoff_le_of_separation
    (ν : CriticalState) (havg : HasBoxAverageBound ν) (hIR : SelectionSlidingInfrared ν)
    {n m : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : Fin n → RealTest) (g : Fin m → RealTest)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hg : ∀ i, HasCompactSupport (g i : Point 2 → ℝ)) :
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ v : Point 2, v 0 = 0 →
      R ^ 2 < ∑ i : Fin 2, v i.succ ^ 2 → ∀ N : ℕ, 32 ≤ N →
      |clippedMomentCovariance (probeFieldLaw ν.val selectionProbe (N : ℝ)⁻¹) B f g v| ≤ ε := by
  obtain ⟨D, hD, hkernel⟩ := selectionProbe_pointwise_decay_of_boxAverage havg hIR
  intro ε hε
  obtain ⟨R, hR, h⟩ := abs_clippedMomentCovariance_cutoff_le_of_pointwiseDecay ν hD hB f g hf hg ε hε
  exact ⟨R, hR, fun v hv hlarge N hN => h v hv hlarge N (by omega) (hkernel N hN)⟩

/-- Uniform pointwise decay on the selected meshes gives clipped product clustering. -/
theorem clippedProbeProductClustering_of_pointwiseDecay (ν : CriticalState)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hpoint : SelectedPointwiseDecay ν N) :
    ClippedProbeProductClustering ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) := by
  obtain ⟨D, hD, hkernel⟩ := hpoint
  intro n m f g hf hg B hB ε hε
  obtain ⟨R, hR, h⟩ := abs_clippedMomentCovariance_cutoff_le_of_pointwiseDecay ν hD
    (zero_le_one.trans hB) f g hf hg ε hε
  refine ⟨R, hR, fun v hv hlarge => ?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℕ)), hkernel] with j hj hker
  exact h v hv hlarge (N j) hj hker

/-- The clipped product estimate holds along every diverging inverse mesh sequence. -/
theorem clippedProbeProductClustering_of_boxAverage (ν : CriticalState)
    (havg : HasBoxAverageBound ν) (hIR : SelectionSlidingInfrared ν)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ClippedProbeProductClustering ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) :=
  clippedProbeProductClustering_of_pointwiseDecay ν hN (hIR.selectedPointwiseDecay havg hN)

/-- MMS comparison supplies the box-average bound in the clipped product estimate. -/
theorem clippedProbeProductClustering_of_inverseScale (ν : CriticalState)
    (mms : SelectionMMS ν) (hIR : SelectionSlidingInfrared ν)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ClippedProbeProductClustering ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) :=
  clippedProbeProductClustering_of_boxAverage ν (mms.boxAverage ν.spinCorrelation_nonneg) hIR hN

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
