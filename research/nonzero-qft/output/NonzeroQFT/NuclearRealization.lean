module

public import NonzeroQFT.NuclearEncoding
public import NonzeroQFT.NuclearEnergy
public import NonzeroQFT.NuclearSeries
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! A concrete strong-dual cutoff realization from a Schwartz coordinate expansion. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set
open scoped Topology ENNReal NNReal

/-- The continuous synthesis map. Its scalar factor undoes the normalization of all
coordinates into the compact unit cube. -/
def radiusCubeRealize (c : ℕ → TemperedField) (hc : HasSummableSeminormBound c) :
    C(RadiusCube, TemperedField) where
  toFun x := (1 + (x.1 : ℝ)) • cubeSeries c x.2
  continuous_toFun := (continuous_const.add (NNReal.continuous_coe.comp continuous_fst)).smul
    ((continuous_cubeSeries hc).comp continuous_snd)

/-- Synthesis recovers the original distribution whenever its weighted coordinate energy
is finite. This uses convergence of the basis expansion in the test space itself. -/
theorem radiusCubeRealize_encode (e : ℕ → RealTest) (q : ℕ → TemperedField)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hexp : ∀ f : RealTest, HasSum (fun n => q n f • e n) f)
    (hc : HasSummableSeminormBound (fun n => b n • q n))
    (u : TemperedField) (hfin : coordinateEnergy e b u ≠ ∞) :
    radiusCubeRealize _ hc (radiusCubeEncode e b (coordinateEnergy e b) u) = u := by
  let x := radiusCubeEncode e b (coordinateEnergy e b) u
  ext f
  have h₁ := (hasSum_apply (hasSum_cubeSeries hc x.2) f).mul_left (1 + (x.1 : ℝ))
  have h₂ := u.hasSum (hexp f)
  apply HasSum.unique _ h₂
  apply h₁.congr_fun
  intro n
  have hn := radiusCubeEncode_coordinate e hb _ u hfin (coordinateTerm_le_coordinateEnergy e b u) n
  change u (q n f • e n) = (1 + (x.1 : ℝ)) * ((x.2 n : ℝ) * (b n * q n f))
  rw [map_smul, smul_eq_mul]
  change (1 + (x.1 : ℝ)) * (x.2 n : ℝ) * b n = u (e n) at hn
  rw [← hn]
  ring

/-- Construct the metric carrier and its laws from a Schauder expansion with summably
dominated synthesis coefficients and uniform, weighted first moments of the basis observables. -/
def cutoffRealizationOfExpansion (laws : ℕ → FieldLaw) (e : ℕ → RealTest)
    (q : ℕ → TemperedField) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hexp : ∀ f : RealTest, HasSum (fun n => q n f • e n) f)
    (hc : HasSummableSeminormBound (fun n => b n • q n))
    {m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n) (hs : Summable m)
    (hbound : ∀ j n, (∫⁻ u : TemperedField, ENNReal.ofReal (‖u (e n)‖ / b n)
      ∂(laws j).toMeasure) ≤ ENNReal.ofReal (m n)) : CutoffRealization laws := by
  let E := coordinateEnergy e b
  refine cutoffRealizationOfRadiusCube laws (radiusCubeEncode e b E)
    (measurable_radiusCubeEncode e b (measurable_coordinateEnergy e b)) (radiusCubeRealize _ hc)
    (fun j => ?_) (∑' n, m n).toNNReal (fun j => ?_)
  · filter_upwards [ae_coordinateEnergy_lt_top hm hs hbound j] with u hu
    exact radiusCubeRealize_encode e q hb hexp hc u hu.ne
  · exact (lintegral_mono (fun u => ENNReal.coe_toNNReal_le_self (a := E u))).trans
      (lintegral_coordinateEnergy_le hm hs hbound j)

/-- Polynomially bounded second moments of the individual basis vectors suffice for
compact containment in the strong dual. Two extra powers make the coordinate-energy
majorant summable. -/
def cutoffRealizationOfPolynomialMoments (laws : ℕ → FieldLaw) (e : ℕ → RealTest)
    (q : ℕ → TemperedField) (hexp : ∀ f : RealTest, HasSum (fun n => q n f • e n) f)
    (hdecay : ∀ d : ℕ, HasSummableSeminormBound (fun n => (1 + (n : ℝ)) ^ d • q n))
    (C : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (hint : ∀ j n, Integrable (fun u : TemperedField => (u (e n)) ^ 2) (laws j).toMeasure)
    (hbound : ∀ j n, (∫ u : TemperedField, (u (e n)) ^ 2 ∂(laws j).toMeasure) ≤
      C * (1 + (n : ℝ)) ^ d) : CutoffRealization laws := by
  let b (n : ℕ) := (1 + (n : ℝ)) ^ (d + 2)
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  exact cutoffRealizationOfExpansion laws e q hb hexp (hdecay (d + 2))
    (fun n => div_nonneg (Real.sqrt_nonneg _) (hb n).le) (summable_sqrt_poly_div C hC d)
    (fun j n => lintegral_coordinateTerm_le_of_secondMoment (laws j) (e n) (hb n)
      (hint j n) (hbound j n))

/-- A covariance estimate by a single continuous Schwartz seminorm is enough when
the basis grows polynomially in every such seminorm. -/
theorem cutoffRealizationOfSeminormEstimate (laws : ℕ → FieldLaw) (e : ℕ → RealTest)
    (q : ℕ → TemperedField) (hexp : ∀ f : RealTest, HasSum (fun n => q n f • e n) f)
    (hdecay : ∀ d : ℕ, HasSummableSeminormBound (fun n => (1 + (n : ℝ)) ^ d • q n))
    (hgrowth : ∀ p : Seminorm ℝ RealTest, Continuous p → ∃ (C : ℝ) (d : ℕ),
      0 < C ∧ ∀ n, p (e n) ≤ C * (1 + (n : ℝ)) ^ d)
    (p : Seminorm ℝ RealTest) (hp : Continuous p) (A : ℝ) (hA : 0 ≤ A)
    (hint : ∀ j n, Integrable (fun u : TemperedField => (u (e n)) ^ 2) (laws j).toMeasure)
    (hcov : ∀ j f, (∫ u : TemperedField, (u f) ^ 2 ∂(laws j).toMeasure) ≤ A * (p f) ^ 2) :
    Nonempty (CutoffRealization laws) := by
  obtain ⟨C, d, _, hg⟩ := hgrowth p hp
  refine ⟨cutoffRealizationOfPolynomialMoments laws e q hexp hdecay (A * C ^ 2) (mul_nonneg hA (sq_nonneg _)) (d * 2)
    hint (fun j n => (hcov j (e n)).trans ?_)⟩
  rw [pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg p _) (hg n) 2) hA

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
