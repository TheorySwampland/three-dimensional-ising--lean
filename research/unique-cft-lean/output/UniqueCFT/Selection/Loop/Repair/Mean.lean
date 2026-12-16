module

public import UniqueCFT.Selection.Loop.Repair.Observation
public import UniqueCFT.Selection.Loop.Repair.Density
import Mathlib.Tactic.Linarith

/-! Integrating the exact lower contact price over the original
physical law reduces it to the one-radius slice integrals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open MeasureTheory Set Filter Real UniqueCFT.Geometry Entropy Sweep AngularProbe
open scoped Classical ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {S : Finset Site → ℝ} {M D : ℝ} {t : ℕ → ℝ} {ij : ℕ × ℕ}

def testLaw (Q : AngularProbe P Ω) :=
  (volume.restrict (Icc (4:ℝ) 8)).prod Q.μ

instance testLaw_finite (Q : AngularProbe P Ω) : IsFiniteMeasure (testLaw Q) := by
  have := Q.probability
  unfold testLaw
  infer_instance

theorem testLaw_range (Q : AngularProbe P Ω) : ∀ᵐ z ∂testLaw Q, z.1 ∈ Icc (4:ℝ) 8 := by
  have := Q.probability
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

def average (Q : AngularProbe P Ω) (S : Finset Site → ℝ) (a : RepairAperture P)
    (i : ℕ) (u : ℝ) (z : ℝ × Ω) :=
  slice S (exp u) (a.angle i) (Splice.angle Q i z.2) z.1

theorem average_measurable (hm : SiteBound S M) (Q : AngularProbe P Ω)
    (a : RepairAperture P) (i : ℕ) (u : ℝ) : Measurable (average Q S a i u) :=
  measurable_slice hm _ _ ((Splice.angle_measurable Q i).comp measurable_snd) measurable_fst

theorem delta_small (Q : AngularProbe P Ω) :
    ∀ᶠ i in atTop, ∀ ω, 1-cos (3*Splice.angle Q i ω) ∈ Icc 0 (1/10000) := by
  have hh := (tendsto_nhdsWithin_iff.mp P.small).1
  filter_upwards [hh.eventually_le_const (by norm_num : (0:ℝ)<1/1000)] with i hi ω
  have ha : 3*Splice.angle Q i ω ≤ 3*(1/1000) :=
    mul_le_mul_of_nonneg_left ((Splice.angle_range Q i ω).2.trans hi) (by norm_num)
  refine ⟨sub_nonneg.mpr (cos_le_one _),?_⟩
  have hp := Splice.angle_pos Q i ω
  linarith only [one_sub_sq_div_two_le_cos (x := 3*Splice.angle Q i ω),
    pow_le_pow_left₀ (by positivity) ha 2]

theorem price_at (h : LoopData P S M) (hQ : Q.Tight) (hd : Splice.Density Q D)
    (a : RepairAperture P) (t : ℕ → ℝ) (ij : ℕ × ℕ) (ω : Ω)
    (hδ : 1-cos (3*Splice.angle Q ij.1 ω) ∈ Icc 0 (1/10000)) :
    (∫⁻ z, ENNReal.ofReal (Q.lowerPrice h a t ij (z,ω))
      ∂testedRadii P.a P.b Q.φ Q.χ (t ij.2)) ≤
      ENNReal.ofReal D * (32 * ∫⁻ T in Icc (4:ℝ) 8, average Q S a ij.1 (t ij.2) (T,ω)) := by
  let u := t ij.2
  let F := charge S (exp u) (a.angle ij.1) (Splice.angle Q ij.1 ω)
  have hF : Measurable (Function.uncurry F) :=
    measurable_charge h.entropy.site _ _ measurable_const measurable_fst measurable_snd
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (tested hQ hd u hδ hF)
  filter_upwards [hQ.localRadii u,supported hQ u] with z hz hw
  have hv : LoopRange (Splice.centered u (z,ω).1) := hz
  rw [price_eq]
  unfold F
  rw [charge,ite_eq_left hw,coordinates (z := (z,ω)) hv]
  simp only [add_sub_cancel_right]
  rfl

theorem mean_le (h : LoopData P S M) (hQ : Q.Tight) (hd : Splice.Density Q D)
    (a : RepairAperture P) (t : ℕ → ℝ) (ij : ℕ × ℕ)
    (hδ : ∀ ω, 1-cos (3*Splice.angle Q ij.1 ω) ∈ Icc 0 (1/10000)) :
    (∫⁻ z, ENNReal.ofReal (Q.lowerPrice h a t ij z) ∂Q.law t ij) ≤
      ENNReal.ofReal D * (32 * ∫⁻ p, average Q S a ij.1 (t ij.2) p ∂testLaw Q) := by
  have := Q.probability
  have := Q.physical.radii_probability (t ij.2)
  have hp := (price_observed Q h a t ij).measurable.ennreal_ofReal
  have hi := average_measurable h.entropy.site Q a ij.1 (t ij.2)
  unfold AngularProbe.law physicalLaw testLaw
  rw [lintegral_prod_symm _ hp.aemeasurable,lintegral_prod_symm _ hi.aemeasurable,
    ← lintegral_const_mul' 32 _ (by norm_num),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω => price_at h hQ hd a t ij ω (hδ ω)

end UniqueCFT.Selection.Loop.Lower
end
