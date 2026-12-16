module

public import UniqueCFT.Entropy.Loop.Fillet.Motion
public import UniqueCFT.Entropy.Loop.Fillet.VelocityBound

/-! Exact pressure work on the moving part of a rounded joint.
The tangent ray and the circular part contribute with different
weights when the radius varies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory TwoSided

variable {s u β : ℝ} (S : Finset Site → ℝ)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hj : IntegrableOn (fun y => pressure S (joint s β u β) (-point s β y)) (Ioi 0))

include hs hu hb

theorem pressure_reading :
    Reading s u β
      (fun x => pressure S (shape s u β) (Complex.mk x (height s u β x)))
      (fun y => pressure S (joint s β u β) (-point s β y)) := by
  constructor
  · intro φ hφ
    exact (congrArg (pressure S (shape s u β))
      (move_arc_height hs hb (Ioc_subset_Icc_self hφ) u).symm).trans (pressure_shape S hs hu hb _)
  · intro y hy
    exact (congrArg (pressure S (shape s u β))
      (move_tail_height hs hb hy u).symm).trans (pressure_shape S hs hu hb _)

include hj

theorem integral_velB :
    IntegrableOn (fun x => velB s u β x *
      pressure S (shape s u β) (Complex.mk x (height s u β x))) (Iio 0) ∧
    (∫ x in Iio 0, velB s u β x * pressure S (shape s u β) (Complex.mk x (height s u β x))) =
      (s+u) * ∫ y in Ioi 0, pressure S (joint s β u β) (-point s β y) :=
  (pressure_reading S hs hu hb).velB_integral hs hu hb hj

theorem integral_velS :
    IntegrableOn (fun x => velS s u β x *
      pressure S (shape s u β) (Complex.mk x (height s u β x))) (Iio 0) ∧
    (∫ x in Iio 0, velS s u β x * pressure S (shape s u β) (Complex.mk x (height s u β x))) =
      s*(∫ φ in Ioc 0 β, (1-cos φ)*pressure S (joint s β u β) (-point s β (rise s φ))) +
        tan (β/2)*(∫ y in Ioi (rise s β), pressure S (joint s β u β) (-point s β y)) :=
  (pressure_reading S hs hu hb).velS_integral hs hu hb hj

theorem integral_abs_velB :
    (∫ x in Iio 0, |velB s u β x * pressure S (shape s u β) (Complex.mk x (height s u β x))|) =
      (s+u) * ∫ y in Ioi 0, |pressure S (joint s β u β) (-point s β y)| :=
  (pressure_reading S hs hu hb).abs_velB hs hu hb hj

theorem integral_abs_velS_le :
    (∫ x in Iio 0, |velS s u β x * pressure S (shape s u β) (Complex.mk x (height s u β x))|) ≤
      tan (β/2) * ∫ y in Ioi 0, |pressure S (joint s β u β) (-point s β y)| :=
  (pressure_reading S hs hu hb).abs_velS hs hu hb hj

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
