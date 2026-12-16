module

public import UniqueCFT.Lattice.Loop.ForceWork
public import UniqueCFT.Selection.PotentialWingMean
public import UniqueCFT.Selection.PotentialPair

/-! Label-wise integrability of the actual two work readings, with
the order fixed by the two physical radius coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Filter Real Entropy.Sweep WingMotion QFTModel.Ising3D

variable (ν : CriticalState) (P : AngularProfile) {F ε : ℝ}

theorem active_measurable (ε : ℝ) : Measurable (active ν ε) :=
  Shoulder.measurable_payment _
    (show Measurable (fun z : MotionPoint => exp z.2.2 * exp z.2.1.2) by fun_prop)
    (show Measurable (fun z : MotionPoint => exp z.2.2 * exp z.2.1.1) by fun_prop)
    (measurable_const.mul measurable_fst)

theorem opposite_measurable (ε : ℝ) : Measurable (opposite ν ε) :=
  Shoulder.measurable_payment _
    (show Measurable (fun z : MotionPoint => exp z.2.2 * exp z.2.1.1) by fun_prop)
    (show Measurable (fun z : MotionPoint => exp z.2.2 * exp z.2.1.2) by fun_prop)
    (measurable_const.mul measurable_fst)

theorem active_positive (he : ε ∈ Ioo 0 π) (z : MotionPoint) (hz : z.1 ∈ Ioc 0 1) :
    0 ≤ active ν ε z :=
  payment_nonneg (planeStripEntropy ν) (mul_pos (exp_pos _) (exp_pos _)) _
    (mul_pos he.1 hz.1) ((mul_le_of_le_one_right he.1.le hz.2).trans_lt he.2)

theorem opposite_positive (he : ε ∈ Ioo 0 π) (z : MotionPoint) (hz : z.1 ∈ Ioc 0 1) :
    0 ≤ opposite ν ε z :=
  payment_nonneg (planeStripEntropy ν) (mul_pos (exp_pos _) (exp_pos _)) _
    (mul_pos he.1 hz.1) ((mul_le_of_le_one_right he.1.le hz.2).trans_lt he.2)

theorem pairWork_split (hf : ForceControl (planeForce ν) P.η F)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hη : P.η ≤ π/2)
    (hp : P.p < 1) (he : ε ∈ Ioc 0 P.η) (t : ℝ) :
    Integrable (wingMean P.α P.p t (opposite ν ε)) (labelSquare P.a P.b) ∧
    Integrable (wingMean P.α P.p t (active ν ε)) (labelSquare P.a P.b) ∧
    (∫ z, wingMean P.α P.p t (opposite ν ε) z + wingMean P.α P.p t (active ν ε) z
        ∂labelSquare P.a P.b) =
      workAverage P.α P.a P.b P.p t (pairWork ν ε) := by
  have hb : ε ∈ Ioo 0 π := ⟨he.1,he.2.trans_lt g.angle⟩
  have hi := pairWork_integrable ν hf g hη he t
  have hw : pairWork ν ε = fun z => opposite ν ε z + active ν ε z :=
    funext fun _ => add_comm _ _
  rw [hw] at hi ⊢
  exact wingMean_split P.kernel P.density.pos hp P.bounds.width
    (opposite_measurable ν ε) (active_measurable ν ε)
    (opposite_positive ν hb) (active_positive ν hb) hi

end UniqueCFT.Selection.Loop
end
