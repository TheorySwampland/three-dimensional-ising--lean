module

public import IsingI.Geometry
public import PositiveFourth.Common
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedSusceptibility
import NonzeroQFT.ContactWickRadius
import NonzeroQFT.EuclideanCutoff
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionTranslateSupport
import NonzeroQFT.SelectionVariance

/-! A uniform lower bound for the spin deficit survives smearing with four
arbitrary nonnegative tests. A fixed compact probe controls the field units. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter MeasureTheory

/-- A nonzero positive test contributes a uniformly positive mass inside
a fixed physical cube. The cube around a point of positivity is translated
by a rounded lattice vector, incurring an error of at most one mesh. -/
private theorem positive_window {N : ℕ → ℕ} (ha : IsMesh (inverseScale N))
    (f : RealTest) (hf : f ≠ 0) (hn : ∀ x, 0 ≤ f x) :
    ∃ K : ℕ, ∃ m : ℝ, 0 < m ∧ ∀ᶠ j in atTop, ∀ L : ℕ, K ≤ L →
      m ≤ ∑ x ∈ box (L * N j), (inverseScale N j)^3 * f (latticePoint (inverseScale N j) x) := by
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (SchwartzMap.ext h)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨δ, hδ, hδx⟩ := exists_between (lt_of_le_of_ne (hn x) hx.symm)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((f.continuous.tendsto x).eventually_const_lt hδx)
  obtain ⟨K, hK⟩ := exists_nat_ge (r + ‖x‖)
  refine ⟨K, (r / 2)^3 * δ, by positivity, ?_⟩
  filter_upwards [ha.2.eventually_lt_const (half_pos hr)] with j hj L hL
  let a := (N j : ℝ)⁻¹
  let d := translationSite a x
  let k := ⌊r / 2 * (N j : ℝ)⌋₊
  let shift : Site ↪ Site := ⟨fun y => y + d, fun _ _ h => add_right_cancel h⟩
  let B := (box k).map shift
  have ha' : 0 < a := ha.1 j
  have hN : 0 < (N j : ℝ) := inv_pos.mp ha'
  have hdist (z : Site) (hz : z ∈ B) : dist (latticePoint a z) x < r := by
    have hsub : z - d ∈ box k := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      change y + d - d ∈ box k
      rwa [add_sub_cancel_right]
    have hd : dist (latticePoint a z) (latticePoint a d) ≤ r / 2 := by
      rw [dist_eq_norm, ← latticeRadius_div_eq_norm_sub (N j) d z, div_le_iff₀ hN]
      exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hsub)).trans
        (Nat.floor_le (by positivity))
    have he : dist (latticePoint a d) x < r / 2 := by
      rw [dist_eq_norm]
      exact (norm_latticePoint_translationSite_sub_le ha' x).trans_lt hj
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hd he).trans_eq
      (add_halves r))
  have hB : B ⊆ box (L * N j) := by
    intro z hz
    apply mem_box_mul_of_latticePoint_norm_le (Nat.cast_pos.mp hN)
    have hz' := hdist z hz
    rw [dist_eq_norm] at hz'
    exact (norm_le_norm_sub_add _ x).trans ((add_le_add_left hz'.le _).trans
      (hK.trans (Nat.cast_le.mpr hL)))
  have hcard : (r / 2 * (N j : ℝ))^3 ≤ B.card := by
    rw [show B.card = (box k).card from Finset.card_map shift, box_card_cast]
    apply pow_le_pow_left₀ (by positivity)
    have hflo : r / 2 * (N j : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hflo, Nat.cast_nonneg (α := ℝ) k]
  calc
    _ = (r / 2 * (N j : ℝ))^3 * (a^3 * δ) := by
      dsimp only [a]
      field_simp
    _ ≤ (B.card : ℝ) * (a^3 * δ) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _z ∈ B, a^3 * δ := by simp
    _ ≤ ∑ z ∈ B, a^3 * f (latticePoint a z) := by
      refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (hball _ (Metric.mem_ball.mpr (hdist z hz))).le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB
      (fun _ _ _ => mul_nonneg (pow_nonneg ha'.le _) (hn _))

/-- The fixed compact selection probe controls the susceptibility factor in
arbitrary probe units. This estimate also holds at vanishing normalization. -/
private theorem selection_moment_le (ν : CriticalState) (p : NormalizationProbe)
    (R : ℕ) (hR : 0 < R) :
    mixedMoment (probeFieldLaw ν p (R : ℝ)⁻¹) (fun _ : Fin 2 => selectionProbe.test) / 27 ≤
      ((normalization ν p (R : ℝ)⁻¹)⁻¹)^2 * (boxSusceptibility ν R / (R : ℝ)^3) := by
  have hm := isMagnetizationAtMesh (inv_pos.mpr (Nat.cast_pos.mpr hR : 0 < (R : ℝ)))
  have he := probeFieldLaw_product_integral ν p hm selectionProbe.test selectionProbe.test
  simp only [← sq] at he
  have hs : normalization ν selectionProbe (R : ℝ)⁻¹ ^ 2 =
      ∫ σ, (rawMagnetization (R : ℝ)⁻¹ σ selectionProbe.test)^2 ∂ν.val.toMeasure :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp only [mixedMoment, Fin.prod_const, he, ← hs]
  refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 27)).mpr ?_
  refine (mul_le_mul_of_nonneg_left (ν.selectionProbe_variance R hR hm).2
    (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- Restrict the nonnegative lattice expansion to the Cartesian product of
the four windows. The cell volumes enter once per insertion. -/
private theorem window_bound (ν : CriticalState) (p : NormalizationProbe)
    (R K : ℕ) (hR : 0 < R) (c : ℝ) (hc : 0 < c)
    (hd : ∀ z : Fin 4 → Site, (∀ i, z i ∈ box (K * R)) →
      c * (boxSusceptibility ν R / (R : ℝ)^3)^2 ≤ spinDeficit ν z)
    (f : Fin 4 → RealTest) (hf : ∀ i x, 0 ≤ f i x)
    (m : Fin 4 → ℝ) (hm : ∀ i, 0 < m i)
    (hwin : ∀ i, m i ≤ ∑ x ∈ box (K * R),
      ((R : ℝ)⁻¹)^3 * f i (latticePoint (R : ℝ)⁻¹ x)) :
    let η := probeFieldLaw ν p (R : ℝ)⁻¹
    c * (mixedMoment η (fun _ : Fin 2 => selectionProbe.test) / 27)^2 * (∏ i, m i) ≤
      fourthDeficit η f := by
  intro η
  let a := (R : ℝ)⁻¹
  let b := (normalization ν p a)⁻¹
  let A := b^2 * (boxSusceptibility ν R / (R : ℝ)^3)
  let S : Fin 4 → Finset Site := fun _ => box (K * R)
  let w (i : Fin 4) (x : Site) := a^3 * f i (latticePoint a x)
  let F (z : Fin 4 → Site) := ∏ i, f i (latticePoint a (z i))
  have hF (z) : 0 ≤ F z := Finset.prod_nonneg fun i _ => hf i _
  have hV : 0 ≤ mixedMoment η (fun _ : Fin 2 => selectionProbe.test) / 27 := by
    simp only [mixedMoment, Fin.prod_const]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have hsum := hasSum_fourthDeficit_probeFieldLaw ν p
    (inv_pos.mpr (Nat.cast_pos.mpr hR : 0 < (R : ℝ))) f
  calc
    _ ≤ c * A^2 * (∏ i, m i) := by
      have hle : mixedMoment η (fun _ : Fin 2 => selectionProbe.test) / 27 ≤ A :=
        selection_moment_le ν p R hR
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hV hle 2) hc.le) (Finset.prod_nonneg fun i _ => (hm i).le)
    _ ≤ c * A^2 * (∏ i, ∑ x ∈ S i, w i x) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun i _ => (hm i).le) (fun i _ => hwin i)) (by positivity)
    _ = ∑ z ∈ Fintype.piFinset S, c * A^2 * ∏ i, w i (z i) := by
      rw [Finset.prod_univ_sum S w, Finset.mul_sum]
    _ ≤ ∑ z ∈ Fintype.piFinset S, cutoffFourthDeficit ν p a z * F z := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hz' := hd z (Fintype.mem_piFinset.mp hz)
      rw [cutoffFourthDeficit_eq]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz' (by positivity)) (hF z))
      simp only [w, Finset.prod_mul_distrib, Fin.prod_const, F, A, b]
      exact le_of_eq (by ring)
    _ ≤ _ := (hsum.summable.sum_le_tsum (Fintype.piFinset S) (fun z _ =>
      mul_nonneg (ν.cutoffFourthDeficit_nonneg p a z) (hF z))).trans_eq hsum.tsum_eq

/-- The fixed selection probe has positive variance in the prescribed units.
Its strictly negative diagonal cumulant excludes zero variance. -/
private theorem selection_moment_pos {μ : FieldLaw} (h : StrictFourth μ) :
    0 < mixedMoment μ (fun _ : Fin 2 => selectionProbe.test) := by
  simp only [mixedMoment, Fin.prod_const]
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun hz => ?_
  have hneg := h selectionProbe.test selectionProbe.nonnegative selectionProbe.nonzero
  rw [← hz, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hneg
  exact hneg.not_ge (integral_nonneg fun _ => by positivity)

/-- A common sequence of bubble scales gives a strictly negative fourth
cumulant for every quartet of nonzero nonnegative Schwartz tests. The tests
may coincide and no support restriction is needed. -/
theorem negativeFourthCumulants {ν : CriticalState} {p : NormalizationProbe}
    {N : ℕ → ℕ} {μ : FieldLaw} (hb : BubbleScales ν N)
    (hl : PositiveFourthLimit ν p N μ) (hlat : HasLatticeBubble ν) :
    QFTModel.Ising3D.QuantumFieldTheory.HasNegativeFourthCumulants μ := by
  intro f hf
  choose K m hm hw using fun i =>
    positive_window hl.tangent.1 (f i) (hf i).1 (hf i).2
  let L := Finset.univ.sup K
  obtain ⟨c, hc, hd⟩ := spinDeficit_lower hb hlat L
  have h₂ := (hl.moments 2 (fun _ => selectionProbe.test)).2.2
  have hD := hl.moments.tendsto_fourthDeficit f
  have hlim : c * (mixedMoment μ (fun _ : Fin 2 => selectionProbe.test) / 27)^2 *
      (∏ i, m i) ≤ fourthDeficit μ f := by
    refine le_of_tendsto_of_tendsto
      ((((h₂.div_const 27).pow 2).const_mul c).mul_const (∏ i, m i)) hD ?_
    filter_upwards [eventually_all.mpr hw] with j hj
    exact window_bound ν p (N j) L (hl.positive j) c hc (hd j) f (fun i => (hf i).2)
      m hm (fun i => hj i L (Finset.le_sup (Finset.mem_univ i)))
  have hpos : 0 < fourthDeficit μ f :=
    lt_of_lt_of_le (mul_pos
      (mul_pos hc (pow_pos (div_pos (selection_moment_pos hl.strictFourth) (by norm_num)) 2))
      (Finset.prod_pos fun i _ => hm i)) hlim
  apply sub_neg.mpr
  simpa only [fourthDeficit, mixedMoment, Fin.prod_univ_two', QFTModel.Ising3D.wickSum]
    using sub_pos.mp hpos

end IsingI
end
