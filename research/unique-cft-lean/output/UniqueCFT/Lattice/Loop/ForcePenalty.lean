module

public import UniqueCFT.Lattice.Loop.ForceCap
public import UniqueCFT.Lattice.Loop.Transport

/-! Pay for the dyadic angular jump with the two actual shoulder
works and the smoothed straight cap. The exponent on the cap is
independent of the error exponent on the finite arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion FiniteArm

variable (ν : CriticalState) (P : AngularProfile) {c K L C : ℝ}

/-- Error after averaging over the two log-radius labels. -/
def WedgeBound (c K L : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 P.η, ∀ t, ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
    angleSlice P.α P.a P.b t (residual ν P ε) u ≤
      L * ε ^ (1 / 32 : ℝ) * (1 + armReading ν P.α 1 t) +
      K * ∫ z, capCharge c (1/12) ε u z.2 * capSignal ν P.α t z ∂capLaw

def workPrice := jumpConstant * 8 * multiplier P.a P.b

def capPrice (c K : ℝ) := jumpConstant * K * (4 / c ^ 2 + 1)

theorem price (hf : ForceControl (planeForce ν) P.η C)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hη : P.η ≤ π / 2)
    (hp : P.p ≤ 1 / 12) (hs : P.η ^ (1 / 12 : ℝ) ≤ P.p)
    (hc : 0 < c) (hc' : c ≤ 1) (hK : 0 ≤ K) (h : WedgeBound ν P c K L)
    (ε : ℝ) (hε : ε ∈ Ioc 0 P.η) (t : ℝ) :
    P.penalty ε t ≤ workPrice P * workAverage P.α P.a P.b P.p t (pairWork ν ε) +
      capPrice c K * P.p * capMean ν P.α P.p ε t +
      (jumpConstant * L) * ε ^ (1 / 32 : ℝ) * (1 + armReading ν P.α 1 t) :=
  P.penalty_of_wedge (hp.trans (by norm_num)) hp hs hc hc' hε hK
    (capMean_nonneg ν P.kernel _ hε.1 t) (paid_integrable ν P hf g hη hε t)
    (residual_integrable ν P g hη hε t) (.of_forall (jump_le ν P ε))
    measurable_snd (capSignal_measurable ν P.α t) (capSignal_nonneg ν P.kernel t)
    (capMean_integrable ν P.kernel P.density.pos hε.1 t) (h ε hε t)
    (paid_average ν P ε t).le le_rfl

/-- The remaining input from the coordinate derivatives is the lower
bound on the two positive parts, before paying for angular motion. -/
def SavedPressure (C A B D : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 P.η, ∀ t, ∃ w : RadiusPressure ν P C A (1 / 32) ε t,
    B * workAverage P.α P.a P.b P.p t (pairWork ν ε) +
      D * P.p * capMean ν P.α P.p ε t ≤ w.remainder

/-- Construction from the retained coordinate estimate and a single
averaged isolated-wedge comparison. -/
def estimate {F A B D d : ℝ} (hf : ForceControl (planeForce ν) P.η F)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hη : P.η ≤ π / 2)
    (hp : P.p ≤ 1 / 12) (hs : P.η ^ (1 / 12 : ℝ) ≤ P.p)
    (hc : 0 < c) (hc' : c ≤ 1) (hK : 0 ≤ K) (hL : 0 ≤ L) (h : WedgeBound ν P c K L)
    (hA : 0 ≤ A) (hw : SavedPressure ν P C A B D)
    (hd : 0 < d) (hb : d + P.v * workPrice P ≤ B) (he : d + P.v * capPrice c K ≤ D) :
    PressureEstimate ν P C (1 / 32) (pairWork ν) (capMean ν P.α P.p) where
  exponent := hp.trans (by norm_num)
  decay := by norm_num
  measurable ε _ := pairWork_measurable ν ε
  nonneg ε hε := (pairWork_control ν g hη hε P.a P.b).mono fun _ hz => hz.1.trans hz.2.1
  finite ε hε := ⟨0, pairWork_integrable ν hf g hη hε 0⟩
  cap ε hε := capMean_nonneg ν P.kernel _ hε.1
  firstError := A
  angleError := jumpConstant * L
  first_nonneg := hA
  angle_nonneg := mul_nonneg jumpConstant_pos.le hL
  firstWork := B
  firstCap := D
  priceWork := workPrice P
  priceCap := capPrice c K
  gain := d
  positive := hd
  speed_work := hb
  speed_cap := he
  pressure := hw
  price := price ν P hf g hη hp hs hc hc' hK h

end UniqueCFT.Selection.Loop
end
