module

public import UniqueCFT.Lattice.Loop.ForceSaved
public import UniqueCFT.Selection.PotentialMixture
public import UniqueCFT.Selection.PotentialPrimitiveIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform angular average at one physical opening, before time
convolution or the power mixture. The derivative is taken only in
the first absolute log-radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion

variable (ν : CriticalState)

abbrev physicalAngle := loopProfile (planeEntropy ν) (planeForce ν)

def filletBox (β x y : ℝ) := ∫ w, physicalAngle ν (x,y) (β*w) ∂angleVolume

def filletPay (β x y : ℝ) :=
  Shoulder.payment (planeEntropy ν) (exp x) (exp y) β

def filletSlope (β x y : ℝ) :=
  π/2 * freeSlope (planeEntropy ν) β x + π * filletPay ν β x y

/-- Finite-increment identity at a single opening on the original lattice. -/
def FilletVariation (η : ℝ) : Prop :=
  ∀ β ∈ Ioc 0 η, ∀ a b y : ℝ, a ≤ b →
    IntegrableOn (fun x => filletSlope ν β x y) (Ioc a b) ∧
    filletBox ν β b y - filletBox ν β a y = ∫ x in Ioc a b, filletSlope ν β x y

variable {ν} {α p F η β ε a b x y : ℝ} {X : Type*} [MeasurableSpace X] {f g r : X → ℝ}

private theorem box_measurable {H : ℝ × ℝ → ℝ → ℝ} (hh : Measurable (Function.uncurry H))
    (hr : Measurable r) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => ∫ w, H (f z,g z) (r z * w) ∂angleVolume) := by
  have hi : Measurable (Function.uncurry (fun z w => H (f z,g z) (r z * w))) :=
    hh.comp (((hf.comp measurable_fst).prodMk (hg.comp measurable_fst)).prodMk
      ((hr.comp measurable_fst).mul measurable_snd))
  exact hi.stronglyMeasurable.integral_prod_right.measurable

theorem filletBox_measurable (hF : ForceControl (planeForce ν) η F)
    (hr : Measurable r) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => filletBox ν (r z) (f z) (g z)) :=
  box_measurable (H := physicalAngle ν) (hF.measurable_profile (planeStripEntropy ν)) hr hf hg

theorem filletPay_measurable (ν : CriticalState)
    (hr : Measurable r) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => filletPay ν (r z) (f z) (g z)) :=
  Shoulder.measurable_payment _ (measurable_exp.comp hf) (measurable_exp.comp hg) hr

theorem filletSlope_measurable (ν : CriticalState)
    (hr : Measurable r) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => filletSlope ν (r z) (f z) (g z)) :=
  (measurable_const.mul (freeSlope_measurable (planeStripEntropy ν) hr hf)).add
    (measurable_const.mul (filletPay_measurable ν hr hf hg))

theorem box_scaled (he : ε ∈ Ioc 0 η) {u : ℝ} (hu : u ∈ Ioc 0 1) : ε*u ∈ Ioc 0 η :=
  ⟨mul_pos he.1 hu.1,(mul_le_of_le_one_right he.1.le hu.2).trans he.2⟩

private theorem angle_reading {H : ℝ × ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry H))
    (he : ε ∈ Ioc 0 η) (hd : MonotoneOn (H (x,y)) (Ioc 0 η))
    (hb : ∃ C : ℝ, ∀ w ∈ Ioc 0 η, |H (x,y) w| ≤ C) :
    AngleReading (fun w => H (x,y) (ε*w)) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨hm.comp (measurable_const.prodMk (measurable_const.mul measurable_id')),
    ⟨C, fun _ hw => hC _ (box_scaled he hw)⟩,?_⟩
  exact fun _ hu _ hv huv => hd (box_scaled he hu) (box_scaled he hv)
    (mul_le_mul_of_nonneg_left huv he.1.le)

theorem box_reading (hf : ForceControl (planeForce ν) η F)
    (he : ε ∈ Ioc 0 η) (x y : ℝ) :
    AngleReading (fun w => physicalAngle ν (x,y) (ε*w)) := by
  obtain ⟨K,U,hs⟩ := planeLogEstimate ν
  refine angle_reading (H := physicalAngle ν) (hf.measurable_profile hs.entropy) he
    (hf.monotone _ _) ⟨profileWeight (planeEntropy ν) K U F (max x y) * (1+|(0:ℝ)|)^2,
      fun w hw => ?_⟩
  simpa only [zero_add] using hf.abs_profile hs (le_max_left x y) (le_max_right x y) hw 0

theorem box_mixture (hf : ForceControl (planeForce ν) η F)
    (hp : 0 < p) (hp' : p < 1) (he : ε ∈ Ioc 0 η) (x y : ℝ) :
    angularAt (powerDensity p) (physicalAngle ν) ε (x,y) =
      ∫ w, workDensity p w * filletBox ν (ε*w) x y ∂angleVolume := by
  rw [angularAt,angleAverage,intervalIntegral.integral_of_le zero_le_one]
  simpa only [filletBox,mul_assoc] using ((box_reading hf he x y).mixture hp hp').2

theorem filletBox_bound (hf : ForceControl (planeForce ν) η F)
    {K U : ℝ} (hs : LogEstimate (planeEntropy ν) (log 2) K U)
    (hb : β ∈ Ioc 0 η) (hx : x ≤ b) (hy : y ≤ b) (v : ℝ) :
    |filletBox ν β (v+x) (v+y)| ≤ profileWeight (planeEntropy ν) K U F b * (1+|v|)^2 := by
  unfold filletBox angleVolume
  rw [←Real.norm_eq_abs]
  have hbnd := fun w (hw : w ∈ Ioc (0:ℝ) 1) =>
    (Real.norm_eq_abs _).trans_le (hf.abs_profile hs hx hy (box_scaled hb hw) v)
  simpa using norm_setIntegral_le_of_norm_le_const (μ := volume)
    (measure_Ioc_lt_top (a := (0:ℝ)) (b := 1)) hbnd

theorem filletPay_bound (hf : ForceControl (planeForce ν) η F)
    (g : Shoulder.Balance (planeEntropy ν) η) (hη : η ≤ π / 2)
    (hb : β ∈ Ioc 0 η) (hx : x ≤ b) (hy : y ≤ b) (v : ℝ) :
    |filletPay ν β (v+x) (v+y)| ≤ (F * (1+log (2+2*exp b))^2) * (1+|v|)^2 := by
  have h₁ := exp_pos (v+x)
  have h₂ := exp_pos (v+y)
  have hn : 0 ≤ 1 + log (2 + exp (v+x) + exp (v+y)) :=
    add_nonneg zero_le_one (log_nonneg (by linarith only [h₁,h₂]))
  have hh := pow_le_pow_left₀ hn (log_size hx hy v) 2
  rw [mul_pow] at hh
  exact (Shoulder.payment_bound (planeStripEntropy ν) g h₁ h₂ hb (hb.2.trans hη)).trans
    ((hf.upper _ _ h₁ h₂ _ hb).trans ((mul_le_mul_of_nonneg_left hh hf.constant).trans_eq
      (mul_assoc _ _ _).symm))

end UniqueCFT.Selection.Loop
end
