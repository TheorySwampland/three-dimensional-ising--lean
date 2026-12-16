module

public import UniqueCFT.Lattice.Report.Response.Term
public import UniqueCFT.Lattice.Report.SensorWindow
import Mathlib.Tactic.Linarith

/-! One compact window and one private odd bit with uniform magnetic
response. The gain, bit kernel and test do not depend on the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {r R a K t : ℝ} {f : RealTest}

def sensor (f : RealTest) (t : ℝ) : Sensor Bool :=
  Sensor.windows (fun _ : Unit => f) (kernel t) (kernel_continuous t)

def score (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem score_abs (b : Bool) : |score b| = 1 := by cases b <;> simp [score]
@[simp] theorem score_flip (b : Bool) : score (!b) = -score b := by cases b <;> simp [score]

theorem sensor_mass (f : RealTest) (t : ℝ) (ω : TemperedField) (b : Bool) :
    1/4 ≤ ((sensor f t).read ω).mass b := bit_mass _ _

theorem sensor_flip (f : RealTest) (t : ℝ) (ω : TemperedField) (b : Bool) :
    ((sensor f t).read (-ω)).mass (!b) = ((sensor f t).read ω).mass b := by
  change (bit (t * -(ω f))).mass (!b) = (bit (t * ω f)).mass b
  rw [mul_neg, bit_flip]

theorem sensor_mean (f : RealTest) (t : ℝ) (ω : TemperedField) :
    ((sensor f t).read ω).mean score = profile (t * ω f) := bit_mean _

theorem sensor_support (ν : CriticalState) (p : NormalizationTest) (t : ℝ)
    (hr : 0 < r) (ha : 0 < a) (hf : IsUnitBumpAt f 0 r) :
    (sensor f t).Supported ν p a (Annulus.core r a) := by
  apply Sensor.supported_windows ν p _ _ _ ha
  exact fun _ => outside_core hr ha hf

theorem window_support (hf : IsUnitBumpAt f 0 r) :
    HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ Metric.closedBall 0 r :=
  ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hf.support,
    closure_minimal hf.support Metric.isClosed_closedBall⟩

/-- The lower bound is uniform in the ambient radius, the calibration
and the mesh. The response bit can be used with additional reports. -/
theorem exists_sensor (ν : CriticalState) (p : NormalizationTest) (hr : 0 < r) (hk : 0 < K) :
    ∃ (f : RealTest), IsUnitBumpAt f 0 r ∧ ∃ t > 0, ∃ c > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (sensor f t).Supported ν p a (Annulus.core r a) ∧
      ∀ R ≥ r, ∀ L, Calibrated ν R a K L →
        c ≤ L (fun σ => ((sensor f t).read (normalizedMagnetization ν p a σ)).mean score) ∧
        L (fun σ => ((sensor f t).read (normalizedMagnetization ν p a σ)).mean score) ≤ K := by
  let f : RealTest := unitBumpTest 0 r hr
  have hf : IsUnitBumpAt f 0 r := isUnitBumpAt_unitBumpTest 0 r hr
  obtain ⟨t,ht,c,hc,h⟩ := positive_profile ν p hr hf hk
  refine ⟨f,hf,t,ht,c,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with a ha hw
  refine ⟨sensor_support ν p t hr ha hf, ?_⟩
  simp only [sensor_mean]
  exact hw

end UniqueCFT.Report.Response
end
