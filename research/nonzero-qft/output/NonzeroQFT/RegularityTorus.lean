module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint analytic extensions of Fourier series with exponential coefficient decay. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Complex NormedSpace
open scoped BigOperators ENNReal NNReal Real Topology

private theorem norm_expSeries_complex (k : ℕ) : ‖expSeries ℂ ℂ k‖ = (k.factorial : ℝ)⁻¹ := by
  simp [expSeries, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin]

/-- An exponential series is analytic at any point where its terms have an absolutely
summable exponential moment of the frequency norms. -/
private theorem analyticAt_tsum_exp_clm {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ι → ℂ) (L : ι → E →L[ℂ] ℂ) (x : E) {r : ℝ≥0} (hr : 0 < r)
    (hmoment : Summable (fun i => ‖a i * Complex.exp (L i x)‖ * Real.exp (‖L i‖ * (r : ℝ)))) :
    AnalyticAt ℂ (fun z => ∑' i, a i * Complex.exp (L i z)) x := by
  let a₀ (i : ι) := a i * Complex.exp (L i x)
  let q (i : ι) (k : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ :=
    a₀ i • (expSeries ℂ ℂ).compContinuousLinearMap (L i) k
  let b (i : ι) (k : ℕ) := ‖a₀ i‖ * ((‖L i‖ * (r : ℝ)) ^ k / (k.factorial : ℝ))
  have hb (i : ι) (k : ℕ) : 0 ≤ b i k := by dsimp [b]; positivity
  have hbexp (i : ι) : HasSum (b i) (‖a₀ i‖ * Real.exp (‖L i‖ * (r : ℝ))) := by
    simpa only [b, ← Real.exp_eq_exp_ℝ] using
      (expSeries_div_hasSum_exp (‖L i‖ * (r : ℝ))).mul_left ‖a₀ i‖
  have hbprod : Summable (Function.uncurry b) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry b) (fun p => hb p.1 p.2)).2
      ⟨fun i => (hbexp i).summable, ?_⟩
    exact hmoment.congr (fun i => (hbexp i).tsum_eq.symm)
  have hbswap : Summable (fun p : ℕ × ι => b p.2 p.1) :=
    hbprod.comp_injective (Equiv.prodComm ℕ ι).injective
  obtain ⟨hbrow, hbrows⟩ := (summable_prod_of_nonneg (f := fun p : ℕ × ι => b p.2 p.1)
    (fun p => hb p.2 p.1)).1 hbswap
  have hq (i : ι) (k : ℕ) : ‖q i k‖ * (r : ℝ) ^ k ≤ b i k := by
    have hcomp := (expSeries ℂ ℂ).norm_compContinuousLinearMap_le (L i) k
    rw [norm_expSeries_complex] at hcomp
    calc
      ‖q i k‖ * (r : ℝ) ^ k ≤ (‖a₀ i‖ * ((k.factorial : ℝ)⁻¹ * ‖L i‖ ^ k)) * (r : ℝ) ^ k := by
        rw [show ‖q i k‖ = ‖a₀ i‖ * ‖(expSeries ℂ ℂ).compContinuousLinearMap (L i) k‖ by
          simp [q, norm_smul]]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)) (by positivity)
      _ = b i k := by dsimp [b]; rw [mul_pow, div_eq_mul_inv]; ring
  have hqrow (k : ℕ) : Summable (fun i => ‖q i k‖ * (r : ℝ) ^ k) :=
    (hbrow k).of_nonneg_of_le (fun i => by positivity) (fun i => hq i k)
  have hqnorm (k : ℕ) : Summable (fun i => ‖q i k‖) :=
    (summable_mul_right_iff (show (r : ℝ) ^ k ≠ 0 by positivity)).1 (hqrow k)
  let p : FormalMultilinearSeries ℂ E ℂ := fun k => ∑' i, q i k
  have hpweighted : Summable (fun k => ‖p k‖ * (r : ℝ) ^ k) := by
    refine hbrows.of_nonneg_of_le (fun k => by positivity) fun k => ?_
    calc
      ‖p k‖ * (r : ℝ) ^ k ≤ (∑' i, ‖q i k‖) * (r : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hqnorm k)) (by positivity)
      _ = ∑' i, ‖q i k‖ * (r : ℝ) ^ k := ((hqnorm k).tsum_mul_right ((r : ℝ) ^ k)).symm
      _ ≤ ∑' i, b i k := (hqrow k).tsum_le_tsum (fun i => hq i k) (hbrow k)
  have hrad := p.le_radius_of_summable_norm hpweighted
  refine (HasFPowerSeriesOnBall.mk hrad (by positivity) ?_).analyticAt
  intro y hy
  have hyr : ‖y‖ ≤ (r : ℝ) := by
    have hy' := ENNReal.coe_lt_coe.mp (mem_eball_zero_iff.mp hy)
    exact_mod_cast hy'.le
  let v (i : ι) (k : ℕ) := q i k (fun _ => y)
  have hv : Summable (Function.uncurry v) := hbprod.of_norm_bounded fun ik => by
    calc
      ‖v ik.1 ik.2‖ ≤ ‖q ik.1 ik.2‖ * ‖y‖ ^ ik.2 := by
        simpa [v] using (q ik.1 ik.2).le_opNorm (fun _ => y)
      _ ≤ ‖q ik.1 ik.2‖ * (r : ℝ) ^ ik.2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyr _) (norm_nonneg _)
      _ ≤ b ik.1 ik.2 := hq _ _
  have hpv (k : ℕ) : p k (fun _ => y) = ∑' i, v i k :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ (fun _ => y)).map_tsum (hqnorm k).of_norm
  have hvi (i : ι) : ∑' k, v i k = a i * Complex.exp (L i (x + y)) := by
    rw [map_add, Complex.exp_add, ← mul_assoc]
    simpa only [v, q, smul_apply, smul_eq_mul,
      FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_def,
      expSeries_apply_eq_div, a₀, ← Complex.exp_eq_exp_ℂ] using
      ((expSeries_div_hasSum_exp (L i y)).mul_left (a i * Complex.exp (L i x))).tsum_eq
  have heq : (∑' k, p k (fun _ => y)) = ∑' i, a i * Complex.exp (L i (x + y)) := by
    simp_rw [hpv]
    rw [hv.tsum_comm]
    exact tsum_congr hvi
  exact heq ▸ (p.summable (Metric.eball_subset_eball hrad hy)).hasSum

private theorem summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
  have hNat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using hNat

private theorem summable_exp_neg_sum_abs_fin {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable (fun n : Fin d → ℤ => Real.exp (-c * ∑ i, |(n i : ℝ)|)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    have h := (summable_exp_neg_abs_int hc).mul_of_nonneg ih
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    let e := (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).symm
    convert h.comp_injective e.injective using 1
    funext n
    rw [Fin.sum_univ_succ, mul_add, Real.exp_add]
    rfl

private theorem summable_exp_neg_sum_abs {d : Type*} [Fintype d] {c : ℝ} (hc : 0 < c) :
    Summable (fun n : d → ℤ => Real.exp (-c * ∑ i, |(n i : ℝ)|)) := by
  let e := Fintype.equivFin d
  have he : Function.Injective (fun n : d → ℤ => n ∘ e.symm) := by
    intro a b hab
    funext i
    simpa [Function.comp_def] using congrFun hab (e i)
  convert (summable_exp_neg_sum_abs_fin (d := Fintype.card d) hc).comp_injective he using 1
  funext n
  congr 2
  exact Fintype.sum_equiv e (fun i : d => |(n i : ℝ)|)
    (fun i : Fin (Fintype.card d) => |(n (e.symm i) : ℝ)|) (by simp)

private def torusFrequency {d : Type*} [Fintype d] (n : d → ℤ) : (d → ℂ) →L[ℂ] ℂ :=
  ∑ i, (2 * Real.pi * Complex.I * (n i : ℂ)) • ContinuousLinearMap.proj i

private theorem torusFrequency_norm_le {d : Type*} [Fintype d] (n : d → ℤ) :
    ‖torusFrequency n‖ ≤ 2 * Real.pi * ∑ i, |(n i : ℝ)| := by
  rw [torusFrequency, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hp : ‖(ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro x
    simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm x i
  calc
    _ = ‖(2 * Real.pi * Complex.I * (n i : ℂ))‖ *
        ‖(ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ)‖ := norm_smul _ _
    _ ≤ ‖(2 * Real.pi * Complex.I * (n i : ℂ))‖ * 1 :=
      mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := by simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]

private theorem torusFrequency_exp_ofReal {d : Type*} [Fintype d] (n : d → ℤ) (x : d → ℝ) :
    Complex.exp (torusFrequency n (fun i => (x i : ℂ))) =
      UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) := by
  simp only [torusFrequency, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.exp_sum, UnitAddTorus.mFourier,
    ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]

private theorem torusFrequency_re_le {d : Type*} [Fintype d] (n : d → ℤ) (z : d → ℂ)
    {r : ℝ} (hz : ∀ i, |(z i).im| ≤ r) :
    (torusFrequency n z).re ≤ (2 * Real.pi * r) * ∑ i, |(n i : ℝ)| := by
  simp only [torusFrequency, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h : -(n i : ℝ) * (z i).im ≤ |(n i : ℝ)| * r := by
    calc
      _ ≤ |-(n i : ℝ) * (z i).im| := le_abs_self _
      _ = |(n i : ℝ)| * |(z i).im| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
  have hterm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
  norm_num [Complex.mul_re, Complex.mul_im]
  linarith only [hterm]

open UnitAddTorus in
/-- Common coordinatewise exponential decay gives one tube and modulus bound for all
the joint extensions. The real trace of each extension is its original periodic function. -/
theorem exists_uniform_analytic_extension_of_mFourierCoeff_decay
    {d : Type*} [Fintype d] [Nonempty d] {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ f : C(UnitAddTorus d, ℂ),
      (∀ (n : d → ℤ) i, ‖mFourierCoeff f n‖ ≤ B * Real.exp (-γ * |(n i : ℝ)|)) →
      ∃ F : (d → ℂ) → ℂ, AnalyticOnNhd ℂ F {z | ∀ i, |(z i).im| < r} ∧
        (∀ z, (∀ i, |(z i).im| < r) → ‖F z‖ ≤ C) ∧
        ∀ x : d → ℝ, F (fun i => (x i : ℂ)) = f (fun i => (x i : UnitAddCircle)) := by
  let c := γ / (Fintype.card d : ℝ)
  let r := c / (8 * Real.pi)
  let s (n : d → ℤ) : ℝ := ∑ i, |(n i : ℝ)|
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := div_pos hγ hd
  have hr : 0 < r := div_pos hc (by positivity)
  have hπr : 2 * Real.pi * r = c / 4 := by dsimp [r]; field_simp; norm_num
  let majorant (n : d → ℤ) := B * Real.exp (-(c / 2) * s n)
  have hmajorant : Summable majorant := (summable_exp_neg_sum_abs (half_pos hc)).mul_left B
  refine ⟨r, hr, ∑' n, majorant n, tsum_nonneg (fun _ => by dsimp [majorant]; positivity), ?_⟩
  intro f hcoef
  let a := mFourierCoeff f
  have hcoeff (n : d → ℤ) : ‖a n‖ ≤ B * Real.exp (-c * s n) := by
    obtain ⟨i, hi⟩ := Finite.exists_max (fun i : d => |(n i : ℝ)|)
    have hsum : s n ≤ (Fintype.card d : ℝ) * |(n i : ℝ)| := by
      simpa only [s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
    have hcγ : c * (Fintype.card d : ℝ) = γ := div_mul_cancel₀ _ hd.ne'
    have hcs := mul_le_mul_of_nonneg_left hsum hc.le
    rw [← mul_assoc, hcγ] at hcs
    exact (hcoef n i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB)
  have ha : Summable a := ((summable_exp_neg_sum_abs (d := d) hc).mul_left B).of_norm_bounded hcoeff
  have hmoment (z : d → ℂ) (hz : ∀ i, |(z i).im| < r) (n : d → ℤ) :
      ‖a n * Complex.exp (torusFrequency n z)‖ * Real.exp (‖torusFrequency n‖ * r) ≤ majorant n := by
    have hRe : (torusFrequency n z).re ≤ (c / 4) * s n := by
      rw [← hπr]
      exact torusFrequency_re_le n z (fun i => (hz i).le)
    have hnorm : ‖torusFrequency n‖ * r ≤ (c / 4) * s n := by
      simpa only [← hπr, mul_right_comm (2 * Real.pi), s] using
        mul_le_mul_of_nonneg_right (torusFrequency_norm_le n) hr.le
    calc
      _ = ‖a n‖ * Real.exp ((torusFrequency n z).re + ‖torusFrequency n‖ * r) := by
        rw [norm_mul, Complex.norm_exp, Real.exp_add, mul_assoc]
      _ ≤ (B * Real.exp (-c * s n)) * Real.exp ((torusFrequency n z).re + ‖torusFrequency n‖ * r) :=
        mul_le_mul_of_nonneg_right (hcoeff n) (Real.exp_nonneg _)
      _ = B * Real.exp (-c * s n + ((torusFrequency n z).re + ‖torusFrequency n‖ * r)) := by
        simp only [Real.exp_add, mul_assoc]
      _ ≤ majorant n := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB
  let F (z : d → ℂ) := ∑' n, a n * Complex.exp (torusFrequency n z)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z hz
    exact analyticAt_tsum_exp_clm a torusFrequency z (r := ⟨r, hr.le⟩) hr
      (hmajorant.of_nonneg_of_le (fun _ => by positivity) (hmoment z hz))
  · intro z hz
    have hterm (n : d → ℤ) : ‖a n * Complex.exp (torusFrequency n z)‖ ≤ majorant n :=
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))).trans (hmoment z hz n)
    have hs := hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm hmajorant)
  · intro x
    simpa only [F, torusFrequency_exp_ofReal, smul_eq_mul] using
      (hasSum_mFourier_series_apply_of_summable ha (fun i => (x i : UnitAddCircle))).tsum_eq

open UnitAddTorus in
/-- Coordinatewise exponential decay of the Fourier coefficients of a continuous
function on the unit torus gives a bounded joint analytic extension. -/
theorem exists_analytic_extension_of_mFourierCoeff_decay {d : Type*} [Fintype d] [Nonempty d]
    (f : C(UnitAddTorus d, ℂ)) {B γ : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ)
    (hcoef : ∀ (n : d → ℤ) i, ‖mFourierCoeff f n‖ ≤ B * Real.exp (-γ * |(n i : ℝ)|)) :
    ∃ r > 0, ∃ C ≥ 0, ∃ F : (d → ℂ) → ℂ,
      AnalyticOnNhd ℂ F {z | ∀ i, |(z i).im| < r} ∧
      (∀ z, (∀ i, |(z i).im| < r) → ‖F z‖ ≤ C) ∧
      ∀ x : d → ℝ, F (fun i => (x i : ℂ)) = f (fun i => (x i : UnitAddCircle)) := by
  obtain ⟨r, hr, C, hC, hF⟩ := exists_uniform_analytic_extension_of_mFourierCoeff_decay (d := d) hB hγ
  exact ⟨r, hr, C, hC, hF f hcoef⟩

/-- The analytic germ at the origin of the lifted torus function. -/
theorem exists_analyticAt_of_mFourierCoeff_le {d : Type*} [Fintype d] [Nonempty d]
    (f : C(UnitAddTorus d, ℂ)) {γ B : ℝ} (hγ : 0 < γ) (hB : 0 ≤ B)
    (hcoef : ∀ (n : d → ℤ) i,
      ‖UnitAddTorus.mFourierCoeff f n‖ ≤ B * Real.exp (-γ * |(n i : ℝ)|)) :
    ∃ F : (d → ℂ) → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ x : d → ℝ, F (fun i => (x i : ℂ)) = f (fun i => (x i : UnitAddCircle)) := by
  obtain ⟨r, hr, C, hC, F, hF, hbound, htrace⟩ :=
    exists_analytic_extension_of_mFourierCoeff_decay f hB hγ hcoef
  exact ⟨F, hF 0 (fun i => by simpa using hr), htrace⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
