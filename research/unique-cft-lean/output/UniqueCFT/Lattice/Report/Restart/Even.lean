module

public import UniqueCFT.Lattice.Report.Restart.Secant
public import UniqueCFT.Lattice.Report.Restart.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An independent calibration bit. Its probability is even in the
magnetic reading and has a positive logarithmic derivative away from
zero. The original odd response remains unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {f : RealTest} {r : ℝ}

def gauge (x : ℝ) := 1/2 - 1/(4*(1+x^2))

theorem gauge_eq (x : ℝ) : gauge x = 1/2 - reciprocal x * (1/4) := by
  unfold gauge reciprocal
  field_simp

@[simp] theorem gauge_neg (x : ℝ) : gauge (-x) = gauge x := by simp [gauge]

theorem gauge_range (x : ℝ) : 1/4 ≤ gauge x ∧ gauge x ≤ 1/2 := by
  rw [gauge_eq]
  have h := le_trans (le_abs_self _) (reciprocal_bound x)
  have hp : 0 ≤ reciprocal x := by unfold reciprocal; positivity
  exact ⟨by linarith,by linarith⟩

theorem gauge_regular : RegularScalar (fun z : Unit → ℝ => gauge (z ())) := by
  have h : RegularScalar (fun z : Unit → ℝ => reciprocal (z ())) := by
    constructor
    · refine ⟨1,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Real.dist_eq,NNReal.coe_one,one_mul]
      exact (reciprocal_change _ _).trans ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist _ _ ()))
    intro z
    have he : AnalyticAt ℝ (fun w : Unit → ℝ => w ()) z :=
      (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).analyticAt z
    exact (analyticAt_const (v := (1:ℝ))).div
      ((analyticAt_const (v := (1:ℝ))).add (he.pow 2)) (by change (1:ℝ)+(z ())^2 ≠ 0; positivity)
  simp_rw [gauge_eq]
  exact (RegularScalar.const _).sub (h.mul_const _)

def evenLaw (z : Unit → ℝ) : Law Bool where
  mass b := if b then gauge (z ()) else 1 - gauge (z ())
  positive b := by
    obtain ⟨h,h'⟩ := gauge_range (z ())
    split <;> linarith
  total := by simp

theorem even_regular (b : Bool) : RegularScalar (fun z => (evenLaw z).mass b) := by
  cases b
  · exact (RegularScalar.const _).sub gauge_regular
  exact gauge_regular

def evenSensor (f : RealTest) : Sensor Bool :=
  Sensor.windows (fun _ : Unit => f) evenLaw (fun b => (even_regular b).continuous)

theorem even_mean (f : RealTest) (X : TemperedField) :
    ((evenSensor f).read X).mean (fun b => if b then 1 else 0) = gauge (X f) := by
  change (evenLaw (fun _ => X f)).mean _ = _
  simp [Law.mean,evenLaw]

theorem even_flip (f : RealTest) (X : TemperedField) (b : Bool) :
    ((evenSensor f).read (-X)).mass b = ((evenSensor f).read X).mass b := by
  change (evenLaw (fun _ => -(X f))).mass b = (evenLaw (fun _ => X f)).mass b
  simp [evenLaw]

theorem evenSensor_regular (hc : HasCompactSupport ⇑f) (hf : tsupport ⇑f ⊆ Metric.ball 0 r) :
    (evenSensor f).Regular r (1/4) := by
  refine ⟨Unit,inferInstance,fun _ => f,evenLaw,fun _ => ⟨hc,hf⟩,even_regular,?_,fun _ => rfl⟩
  intro z b
  change (1:ℝ)/4 ≤ if b then gauge (z ()) else 1 - gauge (z ())
  obtain ⟨hl,hu⟩ := gauge_range (z ())
  split <;> linarith

structure EvenMarker (P : Protocol ν p) (f : RealTest) where
  tag : P.menu.A → Bool
  flip : ∀ b, tag (P.menu.flip b) = tag b
  value : ∀ (i : P.menu.I) (X : TemperedField),
    ((P.menu.rule i).sensor.read X).mean (fun b => if tag b then 1 else 0) = gauge (X f)

theorem EvenMarker.block (M : EvenMarker P f) (i : P.menu.I) {n : ℕ}
    (t : ℝ) (x : Table n P.menu.A) :
    ((P.menu.rule i).block n t P.menu.mark x).mean (fun b => if M.tag b then 1 else 0) =
      gauge (t * U n f P.menu.mark x) := by
  have h := M.value i (tableField n t P.menu.mark x)
  change ((P.menu.rule i).law (fun j =>
    tableField n t P.menu.mark x ((P.menu.rule i).test j))).mean _ = _ at h
  simp only [tableField_apply] at h
  exact h

end UniqueCFT.Report.Restart
end
