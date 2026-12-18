module

public import StressTensor.Affine.Exchange.Table
public import StressTensor.Affine.Mass

/-! Transfer from pointwise two-mask estimates to the averaged and
centered readings. The same priority is used at each corner of the
rectangle, and at both radii in a truncation difference. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D MeasureTheory
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (L2Bound integral_abs_le_of_sq averageIncrement
  averageIncrement_sub cellIncrement)
open UniqueCFT.Report.Response (size)
open StressTensor.Local (doubleIncrement double_apply)

variable {ν : CriticalState} {s t : ℕ} {D E : Finset Site} {B : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def fluctuation (ν : CriticalState) (F : Reading) : Reading :=
  fun σ => F σ - ∫ τ, F τ ∂ν.val.toMeasure

theorem fluctuation_sub {F G : Reading} (ν : CriticalState)
    (hf : SpinLocal D F) (hg : SpinLocal E G) :
    fluctuation ν F - fluctuation ν G = fluctuation ν (F-G) := by
  funext σ
  simp only [fluctuation,Pi.sub_apply,
    integral_sub (hf.integrable ν.val) (hg.integrable ν.val)]
  ring

theorem fluctuation_size {F : Reading} (h : L2Bound ν.val.toMeasure F B) :
    size ν (fluctuation ν F) ≤ B :=
  integral_abs_le_of_sq (center_bound h).memLp h.nonneg (center_bound h).integral_le

theorem double_support {L : Finset ι → Finset κ → Reading}
    (hl : ∀ P Q, SpinLocal D (L P Q)) (i : ι) (j : κ) :
    SpinLocal D (doubleIncrement L i j) :=
  average_local D (fun P => average_local D (hl P) j) i

theorem double_center {L : Finset ι → Finset κ → Reading}
    (ν : CriticalState) (hl : ∀ P Q, SpinLocal D (L P Q)) (i : ι) (j : κ) :
    doubleIncrement (fun P Q => fluctuation ν (L P Q)) i j =
      fluctuation ν (doubleIncrement L i j) := by
  have he (P) : averageIncrement (fun Q => fluctuation ν (L P Q)) j =
      fluctuation ν (averageIncrement (L P) j) :=
    funext (average_center ν D (hl P) j)
  unfold doubleIncrement
  simp_rw [he]
  exact funext (average_center ν D (fun P => average_local D (hl P) j) i)

theorem double_l2 {L : Finset ι → Finset κ → Reading}
    (i : ι) (j : κ) (hl : ∀ P Q, L2Bound ν.val.toMeasure
      (fun σ => (L (insert i P) (insert j Q) σ - L P (insert j Q) σ) -
        (L (insert i P) Q σ - L P Q σ)) B) :
    L2Bound ν.val.toMeasure (doubleIncrement L i j) B := by
  apply average_bound
  intro P _
  rw [cellIncrement, ← averageIncrement_sub]
  exact average_bound j (fun Q _ => hl P Q)

theorem double_difference_l2 {L H : Finset ι → Finset κ → Reading}
    (i : ι) (j : κ) (hl : ∀ P Q, L2Bound ν.val.toMeasure
      (fun σ => (L P (insert j Q) σ - L P Q σ) - (H P (insert j Q) σ - H P Q σ)) B) :
    L2Bound ν.val.toMeasure (doubleIncrement L i j - doubleIncrement H i j) (B+B) := by
  have he (P : Finset ι) : L2Bound ν.val.toMeasure
      (averageIncrement (L P) j - averageIncrement (H P) j) B := by
    rw [← averageIncrement_sub]
    apply average_bound
    intro Q _
    refine (hl P Q).congr (.of_forall fun σ => ?_)
    exact sub_sub_sub_comm _ _ _ _
  rw [doubleIncrement, doubleIncrement, ← averageIncrement_sub]
  exact average_bound i (fun P _ => (he (insert i P)).sub (he P))

variable (ν : CriticalState) (m : Mode) (s : ℕ) (p q : Frame t)
    (D : Finset Site) (x y : Site) (u : Speed)

def raw (P : Finset (p.Label D x)) (Q : Finset (q.Label D y)) :=
  (setting ν m s p q D x y P Q).read ν u

theorem raw_local (P : Finset (p.Label D x)) (Q : Finset (q.Label D y)) :
    SpinLocal D (raw ν m s p q D x y u P Q) :=
  meanScore_local _ _ _ _ _ _

theorem coupled_center :
    coupled ν m s p q D x y u = fluctuation ν
      (doubleIncrement (raw ν m s p q D x y u) (p.origin D x) (q.origin D y)) := by
  rw [coupled, double_apply, ← double_center ν (raw_local ν m s p q D x y u)]
  refine congrArg (fun f => doubleIncrement f (p.origin D x) (q.origin D y)) ?_
  funext P Q
  rw [setting_table m p q P Q]
  rfl

end StressTensor.Affine.Exchange
end
