module

public import StressTensor.Affine.Locality.Patch
public import StressTensor.Affine.Locality.Raw
public import StressTensor.Affine.Partition.Centered

/-! Linear readings of a fixed setting. The same summation argument
works for the spin projection and for the original two-noise reading.
Only adjacent settings in the comparison rectangle are coupled. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

abbrev Velocity := Site → Point 2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {D E : Finset Site} {q q' : Setting D}
    {s m : ℕ} {α d H l N C : ℝ} {o p : Site} {u : Velocity}

structure Evaluation (ν : CriticalState) (D : Finset Site) (μ : Measure Ω) where
  run : Setting D → Velocity →ₗ[ℝ] (Ω → ℝ)
  congr : ∀ q : Setting D, ∀ u v : Velocity, (∀ i ∈ D, q.b i ≠ 0 → u i = v i) →
    run q u = run q v
  single : ∀ (q : Setting D) (u : Velocity) (C : ℝ),
    L2Bound (Local.reportLaw (prior ν D) (fun ω => select q.mask (signal D q.b ω) 0))
      (score ν D q.b u 0) C → L2Bound μ (run q u) C

namespace Evaluation

variable (R : Evaluation ν D μ)

def Bridge (q q' : Setting D) : Prop :=
  ∀ (u : Velocity) (B : Finset ↥D) (C : ℝ),
    (∀ i ∈ B, q.b i.val = q'.b i.val ∧ (i ∈ q.mask ↔ i ∈ q'.mask)) →
    JointEstimate ν q q' u B C → L2Bound μ (R.run q' u - R.run q u) C

def rectangle (a b c f : Setting D) : Velocity →ₗ[ℝ] (Ω → ℝ) :=
  (R.run f - R.run c) - (R.run b - R.run a)

theorem rectangle_apply (a b c f : Setting D) (v : Velocity) :
    R.rectangle a b c f v = (R.run f v - R.run c v) - (R.run b v - R.run a v) := rfl

theorem rectangle_swap (a b c f : Setting D) :
    R.rectangle a b c f = R.rectangle a c b f := by
  unfold rectangle
  abel

theorem rectangle_congr (a b c f : Setting D) {v : Velocity}
    (h : ∀ i ∈ D, u i = v i) : R.rectangle a b c f u = R.rectangle a b c f v := by
  have he (q : Setting D) := R.congr q u v fun i hi _ => h i hi
  rw [rectangle_apply, rectangle_apply, he, he, he, he]

theorem crude (h : Patch ν s α d l H N C)
    {a b c f : Setting D} (ha : Allowed ν s d a) (hb : Allowed ν s d b)
    (hc : Allowed ν s d c) (hf : Allowed ν s d f) (hu : Small o s l H u) :
    L2Bound μ (R.rectangle a b c f u) (4*C) := by
  have aux (q : Setting D) (hq : Allowed ν s d q) :=
    R.single q u C (h.single q hq o u hu)
  rw [show 4*C = (C + C) + (C + C) by ring]
  exact ((aux f hf).sub (aux c hc)).sub ((aux b hb).sub (aux a ha))

theorem paired (h : Patch ν s α d l H N C) (hs : 0 < s) (hl : l ≤ 1)
    (hq : Allowed ν s d q) (hq' : Allowed ν s d q') (hb : R.Bridge q q')
    {T : Finset Site} (hm : 2*s ≤ m) (ht : Match q q' T)
    (hband : Band o p m T) (hf : Full ν s α D q.b p m) (hu : Small o s l H u) :
    L2Bound μ (R.run q' u - R.run q u) (C * ((m:ℝ)/s)^(-N)) := by
  apply hb u (Norm.patch D s l o)
  · exact fun i hi => ht i (hband.disjoint hm hs hl hi)
  exact h.pair q q' hq hq' T p o m hm ht hband hf u hu

theorem zero_off (hu : ∀ i ∈ D, q.b i ≠ 0 → u i = 0) : R.run q u = 0 := by
  rw [R.congr q u 0 hu, map_zero]

end Evaluation

theorem score_congr_velocity (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u v : Velocity) (h : ∀ i ∈ D, b i ≠ 0 → u i = v i) :
    score ν D b u 0 = score ν D b v 0 := by
  have he : direction D b u 0 = direction D b v 0 := by
    funext ω
    ext i
    by_cases hi : b i.val = 0
    · simp [direction, UniqueCFT.Transfer.record, rawDirection, hi]
    simp only [direction, UniqueCFT.Transfer.record, rawDirection, change,
      WithLp.ofLp_toLp, h i.val i.property hi]
  rw [score, score, he]

end StressTensor.Affine.Locality
end
