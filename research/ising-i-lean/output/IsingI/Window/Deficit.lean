module

public import IsingI.FourPoint
public import IsingI.Geometry
public import IsingI.BubbleDefinition
public import QFTModel.Ising3D.StatisticalMechanics.Definition
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedSusceptibility
import NonzeroQFT.EuclideanCutoff
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionMMS
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! A lower bound on the unnormalized fourth deficit at any sufficiently
small positive real spacing. All estimates take place on the lattice. -/

@[expose] public section
noncomputable section
namespace IsingI.Window

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open QFTModel.Ising3D (NormalizationTest centeredFourthCumulant)
open QFTModel.Ising3D.StatisticalMechanics (magnetizationFourthCumulant)
open Filter MeasureTheory
open scoped Topology

/-- Include the cell volume in every lattice weight. -/
private def cell (a : ℝ) (f : RealTest) (z : Site) : ℝ :=
  a^3 * f (latticePoint a z)

/-- Absolute convergence of the products for any fixed number of insertions. -/
private theorem hasSum_product {n : ℕ} (g : Fin n → Site → ℝ) (b : Fin n → ℝ)
    (h : ∀ i, HasSum (g i) (b i)) :
    HasSum (fun z : Fin n → Site => ∏ i, g i (z i)) (∏ i, b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i => g i.succ) (fun i => b i.succ) (fun i => h i.succ)
    have hp := (h 0).mul ht
      (summable_mul_of_summable_norm (h 0).summable.norm ht.summable.norm)
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => Site)).hasSum_iff.mp
    unfold Function.comp
    simpa only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ] using hp

/-- Expansion of the raw magnetization moments. The absolute value of
each spin product is one, so the majorant is the product of cell weights. -/
private theorem hasSum_raw (ν : CriticalState) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (f : Fin n → RealTest) :
    HasSum (fun z : Fin n → Site => (∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure) *
        ∏ i, cell a (f i) (z i))
      (∫ σ, ∏ i, rawMagnetization a σ (f i) ∂ν.val.toMeasure) := by
  let F (z : Fin n → Site) (σ : SpinConfiguration) := ∏ i, spinAtom a σ (z i) (f i)
  have hs (σ : SpinConfiguration) :
      (∑' z, F z σ) = ∏ i, rawMagnetization a σ (f i) :=
    (hasSum_product (fun i z => spinAtom a σ z (f i)) _
      (fun i => hasSum_apply ((isMagnetizationAtMesh ha).1 σ) (f i))).tsum_eq
  have hi (z : Fin n → Site) : Integrable (F z) ν.val.toMeasure := by
    have hc : Continuous (F z) := continuous_finsetProd _ fun i _ =>
      (continuous_eval_const (f i)).comp (continuous_spinAtom a (z i))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hatom (σ : SpinConfiguration) (z : Site) (i : Fin n) :
      spinAtom a σ z (f i) = spinValue σ z * cell a (f i) z := by
    change a^3 * spinValue σ z * f i (latticePoint a z) = _
    unfold cell
    ring
  have hsum : Summable fun z => ∫ σ, ‖F z σ‖ ∂ν.val.toMeasure := by
    have hn (σ : SpinConfiguration) (z : Site) : ‖spinValue σ z‖ = 1 := by
      cases h : σ z <;> simp [spinValue, h]
    have hw (i : Fin n) : Summable (fun z => ‖cell a (f i) z‖) := by
      simpa only [cell, norm_mul] using (summable_norm_latticePoint ha (f i)).mul_left ‖a^3‖
    simp only [F, hatom, norm_prod, norm_mul, hn, one_mul, integral_const, probReal_univ,
      one_smul]
    exact (hasSum_product (fun i z => ‖cell a (f i) z‖) _ (fun i => (hw i).hasSum)).summable
  have hterm (z) : (∫ σ, F z σ ∂ν.val.toMeasure) =
      (∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure) * ∏ i, cell a (f i) (z i) := by
    simp only [F, hatom, Finset.prod_mul_distrib, integral_mul_const]
  simpa only [hs, hterm] using hasSum_integral_of_summable_integral_norm hi hsum

/-- Arrange four labelled sites in two ordered pairs for one Wick term. -/
private def split (π : Equiv.Perm (Fin 4)) :
    (Fin 4 → Site) ≃ (Fin 2 → Site) × (Fin 2 → Site) :=
  (Equiv.piCongrLeft (fun _ : Fin 4 => Site)
    ((finSumFinEquiv (m := 2) (n := 2)).trans π)).symm.trans
    (Equiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => Site))

private theorem split_apply (π : Equiv.Perm (Fin 4)) (z : Fin 4 → Site) :
    split π z = (![z (π 0), z (π 1)], ![z (π 2), z (π 3)]) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem hasSum_pair (ν : CriticalState) {a : ℝ} (ha : 0 < a)
    (f : Fin 4 → RealTest) (π : Equiv.Perm (Fin 4)) :
    HasSum (fun z : Fin 4 → Site =>
      (spinCorrelation ν (z (π 1) - z (π 0)) * spinCorrelation ν (z (π 3) - z (π 2))) *
        ∏ i, cell a (f i) (z i))
      ((∫ σ, rawMagnetization a σ (f (π 0)) * rawMagnetization a σ (f (π 1)) ∂ν.val.toMeasure) *
       (∫ σ, rawMagnetization a σ (f (π 2)) * rawMagnetization a σ (f (π 3)) ∂ν.val.toMeasure)) := by
  have hh (i j : Fin 4) := hasSum_raw ν ha ![f i, f j]
  simp only [Fin.prod_univ_two, ν.correlate, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
  have h := hh (π 0) (π 1)
  have k := hh (π 2) (π 3)
  have hprod := h.mul k (summable_mul_of_summable_norm h.summable.norm k.summable.norm)
  refine ((split π).hasSum_iff.mpr hprod).congr_fun fun z => ?_
  rw [← Equiv.prod_comp π (fun i => cell a (f i) (z i))]
  simp only [Function.comp_apply, split_apply, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- All ordered quadruples contribute, including coincident sites. -/
private theorem hasSum_deficit (ν : CriticalState) {a : ℝ} (ha : 0 < a)
    (f : Fin 4 → NormalizationTest) :
    HasSum (fun z : Fin 4 → Site => spinDeficit ν z * ∏ i, cell a (f i).test (z i))
      (-magnetizationFourthCumulant ν a f) := by
  let g : Fin 4 → RealTest := fun i => (f i).test
  have h₁ := hasSum_pair ν ha g (Equiv.refl _)
  have h₂ := hasSum_pair ν ha g (Equiv.swap 1 2)
  have h₃ := hasSum_pair ν ha g ((Equiv.swap 1 2).trans (Equiv.swap 2 3))
  have h₄ := hasSum_raw ν ha g
  have h := ((h₁.add h₂).add h₃).sub h₄
  unfold magnetizationFourthCumulant centeredFourthCumulant QFTModel.Ising3D.wickSum
  rw [neg_sub]
  simp (disch := decide) only [spinDeficit, sub_mul, add_mul, Equiv.refl_apply,
    Equiv.trans_apply, Equiv.swap_apply_def, ite_eq_left, ite_eq_right] at h ⊢
  exact h

private theorem lattice_dist {a : ℝ} (ha : 0 < a) (z d : Site) :
    dist (latticePoint a z) (latticePoint a d) = a * (latticeRadius (z - d) : ℝ) := by
  have he : latticePoint a z - latticePoint a d = a • latticePoint 1 (z - d) := by
    ext i
    simp [latticePoint, mul_sub]
  rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg ha.le, latticeRadius_cast]

private theorem lattice_mem_box {a : ℝ} (ha : 0 < a) {z : Site} {L : ℕ}
    (hz : ‖latticePoint a z‖ ≤ L) : z ∈ box (L * ⌈a⁻¹⌉₊) := by
  have he := lattice_dist ha z 0
  rw [show latticePoint a 0 = 0 by ext i; simp [latticePoint],
    dist_zero_right, sub_zero] at he
  rw [he, mul_comm, ← le_div_iff₀ ha, div_eq_mul_inv] at hz
  apply mem_box_iff_latticeRadius_le.mpr
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact hz.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))

/-- Every nonzero nonnegative test has positive cell mass in a fixed
physical box. We round its center on the actual mesh, which is arbitrary. -/
private theorem positive_window (f : RealTest) (hf : f ≠ 0) (hn : ∀ x, 0 ≤ f x) :
    ∃ K : ℕ, ∃ m : ℝ, 0 < m ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ L : ℕ, K ≤ L →
      m ≤ ∑ x ∈ box (L * ⌈a⁻¹⌉₊), cell a f x := by
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (SchwartzMap.ext h)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨δ, hδ, hδx⟩ := exists_between (lt_of_le_of_ne (hn x) hx.symm)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((f.continuous.tendsto x).eventually_const_lt hδx)
  obtain ⟨K, hK⟩ := exists_nat_ge (r + ‖x‖)
  refine ⟨K, (r / 2)^3 * δ, by positivity, ?_⟩
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hpos, (eventually_lt_nhds (half_pos hr)).filter_mono nhdsWithin_le_nhds]
    with a ha har L hL
  let d := translationSite a x
  let k := ⌊r / 2 / a⌋₊
  let shift : Site ↪ Site := ⟨fun y => y + d, fun _ _ h => add_right_cancel h⟩
  let B := (box k).map shift
  have hdist (z : Site) (hz : z ∈ B) : dist (latticePoint a z) x < r := by
    have hsub : z - d ∈ box k := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      change y + d - d ∈ box k
      rwa [add_sub_cancel_right]
    have hd : dist (latticePoint a z) (latticePoint a d) ≤ r / 2 := by
      rw [lattice_dist ha, mul_comm, ← le_div_iff₀ ha]
      exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hsub)).trans
        (Nat.floor_le (by positivity))
    have he : dist (latticePoint a d) x < r / 2 := by
      rw [dist_eq_norm]
      exact (norm_latticePoint_translationSite_sub_le ha x).trans_lt har
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hd he).trans_eq
      (add_halves r))
  have hB : B ⊆ box (L * ⌈a⁻¹⌉₊) := by
    intro z hz
    apply lattice_mem_box ha
    have hz' := hdist z hz
    rw [dist_eq_norm] at hz'
    exact (norm_le_norm_sub_add _ x).trans ((add_le_add_left hz'.le _).trans
      (hK.trans (Nat.cast_le.mpr hL)))
  have hcard : (r / 2 / a)^3 ≤ B.card := by
    rw [show B.card = (box k).card from Finset.card_map shift, box_card_cast]
    apply pow_le_pow_left₀ (by positivity)
    have hflo : r / 2 / a < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hflo, Nat.cast_nonneg (α := ℝ) k]
  calc
    _ = (r / 2 / a)^3 * (a^3 * δ) := by field_simp
    _ ≤ (B.card : ℝ) * (a^3 * δ) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _z ∈ B, a^3 * δ := by simp
    _ ≤ ∑ z ∈ B, cell a f z := by
      refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (hball _ (Metric.mem_ball.mpr (hdist z hz))).le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB
      (fun _ _ _ => mul_nonneg (pow_nonneg ha.le _) (hn _))

/-- Restrict the nonnegative sum to one box per insertion. The common
lower bound on the deficit factors out of the product of the masses. -/
private theorem restrict_deficit (ν : CriticalState) {a : ℝ} (ha : 0 < a)
    (f : Fin 4 → NormalizationTest) (S : Finset Site) (m : Fin 4 → ℝ)
    (hm : ∀ i, 0 < m i) (hw : ∀ i, m i ≤ ∑ x ∈ S, cell a (f i).test x)
    {E : ℝ} (hE : 0 ≤ E)
    (hd : ∀ z : Fin 4 → Site, (∀ i, z i ∈ S) → E ≤ spinDeficit ν z) :
    E * (∏ i, m i) ≤ -magnetizationFourthCumulant ν a f := by
  let w (i : Fin 4) := cell a (f i).test
  let F (z : Fin 4 → Site) := ∏ i, w i (z i)
  let T : Fin 4 → Finset Site := fun _ => S
  have hF (z) : 0 ≤ F z := Finset.prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg ha.le _) ((f i).nonnegative _)
  have hsum := hasSum_deficit ν ha f
  calc
    _ ≤ E * (∏ i, ∑ x ∈ T i, w i x) :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun i _ => (hm i).le) (fun i _ => hw i)) hE
    _ = ∑ z ∈ Fintype.piFinset T, E * F z := by
      rw [Finset.prod_univ_sum T w, Finset.mul_sum]
    _ ≤ ∑ z ∈ Fintype.piFinset T, spinDeficit ν z * F z :=
      Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right
        (hd z (Fintype.mem_piFinset.mp hz)) (hF z)
    _ ≤ _ := (hsum.summable.sum_le_tsum (Fintype.piFinset T)
      (fun z _ => mul_nonneg (spinDeficit_nonneg ν z) (hF z))).trans_eq hsum.tsum_eq

/-- For a fixed quartet, the raw deficit dominates the squared mean
correlation on the reciprocal scale, uniformly on all small real meshes. -/
theorem raw_gap (ν : CriticalState) (hB : UniformBubble ν) (f : Fin 4 → NormalizationTest) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c * (boxSusceptibility ν ⌈a⁻¹⌉₊ / (⌈a⁻¹⌉₊ : ℝ)^3)^2 ≤
        -magnetizationFourthCumulant ν a f := by
  choose K m hm hw using fun i =>
    positive_window (f i).test (f i).nonzero (f i).nonnegative
  let L := Finset.univ.sup K
  obtain ⟨C, hC, hbound⟩ := hB
  obtain ⟨c, hc, hd⟩ := spinDeficit_lower_of_bubble (hasLatticeBubble ν) hC L
  refine ⟨c * ∏ i, m i, mul_pos hc (Finset.prod_pos fun i _ => hm i), ?_⟩
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hhalf : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hhalf, eventually_all.mpr hw] with a ha ha' hwin
  let R := ⌈a⁻¹⌉₊
  have hR : 2 ≤ R := by
    have hi : (2 : ℝ) ≤ a⁻¹ := by
      rw [← one_div, le_div_iff₀ ha]
      linarith only [ha']
    exact_mod_cast (show (2 : ℝ) ≤ R from hi.trans (Nat.le_ceil _))
  rw [mul_right_comm c]
  refine restrict_deficit ν ha f (box (L * R)) m hm
    (fun i => hwin i L (Finset.le_sup (Finset.mem_univ i))) (by positivity) ?_
  intro z hz
  exact hd R (by omega) (hbound R hR) 0 z (by simpa only [sub_zero] using hz)

end IsingI.Window
end
