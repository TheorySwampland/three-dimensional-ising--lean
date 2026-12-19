module

public import StressTensor.IsingIII.RealTime.Tube.Increment
public import UniqueCFT.Conformal.Domain.TraceFrame
public import UniqueCFT.Conformal.Spectrum.Adjoint

/-! Single-step Wick identification in the original reconstruction.
The spatial displacement is real and the imaginary time increment is
exactly the heat time. The increment may be split at any separating
plane between the two insertions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Tube

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable (R : WightmanFamily 2) {z w : PointC} {a b : Point 2} {t : ℝ} {u : ℂ}

open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join foot_sub)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.OsterwalderSchraderAxiom (orderedPositiveTimeRegion)
open scoped ComplexConjugate

/-- Reflection of a complex displacement under taking adjoints. -/
def reflected (z : PointC) : PointC := fun j => -(conj (z j))

theorem realPart_reflected (z : PointC) : realPart (reflected z) = -realPart z := by
  funext i
  simp [realPart, reflected]

theorem imagPart_reflected (z : PointC) : imagPart (reflected z) = imagPart z := by
  funext i
  simp [imagPart, reflected]

theorem reflected_closed (hz : z ∈ closed) : reflected z ∈ closed := by
  change imagPart _ ∈ closedFutureCone 2
  rw [imagPart_reflected]
  exact hz

theorem damping_adjoint (ha : a ∈ closedFutureCone 2) :
    (damping R a).adjoint = damping R a := by
  rw [damping_eq R ha]
  simpa only [vertical, Complex.ofReal_one, one_mul] using!
    vertical_selfAdjoint (positiveSpectrum R a ha) zero_le_one

theorem Z_adjoint (hz : z ∈ closed) : (Z R z).adjoint = Z R (reflected z) := by
  rw [Z, Z, ContinuousLinearMap.adjoint_comp, GNS.adjoint_translation, damping_adjoint R hz,
    realPart_reflected, imagPart_reflected]
  exact ContinuousLinearMap.ext (damping_translation R hz _)

theorem Z_inner (hz : z ∈ closed) (x y : GNS.space R) :
    ⟪x, Z R z y⟫_ℂ = ⟪Z R (reflected z) x, y⟫_ℂ := by
  rw [← Z_adjoint R hz, ContinuousLinearMap.adjoint_inner_left]

def wickPoint (a : Point 2) : PointC :=
  fun i => if i = 0 then Complex.I * (a 0 : ℂ) else (a i : ℂ)

theorem wickPoint_sub (a b : Point 2) : wickPoint (a-b) = wickPoint a - wickPoint b := by
  funext i
  by_cases hi : i = 0 <;> simp [wickPoint, hi, mul_sub]

theorem wickPoint_split (a : Point 2) :
    wickPoint a = realPoint (join 0 (foot a)) + timeAxis (vertical (a 0)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [wickPoint, realPoint, timeAxis, ray, vertical, mul_comm, Diamond.time]
  | succ j =>
    have he : Diamond.time j.succ = 0 := by fin_cases j <;> rfl
    simp [wickPoint, realPoint, timeAxis, ray, he, foot]

theorem wickPoint_closed (ha : 0 ≤ a 0) : wickPoint a ∈ closed := by
  rw [wickPoint_split]
  exact closed_add (real_closed _) (heat_closed ha)

theorem wickPoint_region (ha : 0 < a 0) : wickPoint a ∈ region := by
  rw [wickPoint_split, add_comm]
  exact region_add (heat_region ha) (real_closed _)

theorem Z_wick (ha : 0 ≤ a 0) (x : GNS.space R) :
    Z R (wickPoint a) x = GNS.translation R (join 0 (foot a)) ((timeHeat R).T (a 0) x) := by
  rw [wickPoint_split, Z_add R (real_closed _) (heat_closed ha), Z_real, Z_heat R ha]

theorem Z_wick_sub (hab : a 0 ≤ b 0) (x : GNS.space R) :
    Z R (wickPoint b - wickPoint a) x =
      GNS.translation R (join 0 (foot b - foot a)) ((timeHeat R).T (b 0 - a 0) x) := by
  rw [← wickPoint_sub, Z_wick R (a := b-a) (sub_nonneg.mpr hab), foot_sub]
  rfl

theorem Z_wick_join (y : Place) (ht : 0 ≤ t) (x : GNS.space R) :
    Z R (wickPoint (join t y)) x = GNS.translation R (join 0 y) ((timeHeat R).T t x) := by
  rw [Z_wick R (by simpa using ht : 0 ≤ join t y 0), foot_join, join_zero]

/-- Split the same displacement at the plane with time coordinate t. -/
theorem Z_wick_split (hl : a 0 ≤ t) (hr : t ≤ b 0) (x : GNS.space R) :
    Z R (wickPoint b - wickPoint a) x =
      (timeHeat R).T (t - a 0) (GNS.translation R (join 0 (foot b - foot a))
        ((timeHeat R).T (b 0 - t) x)) := by
  rw [Z_wick_sub R (hl.trans hr), heat_translation R Diamond.time time_future (sub_nonneg.mpr hl),
    ← (timeHeat R).add _ _ (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  rw [show t - a 0 + (b 0 - t) = b 0 - a 0 by ring]

variable {n : ℕ} {q : Config 2 n} {i j : Fin n}

theorem wickRotate_eq (q : Config 2 n) (i : Fin n) : wickRotate q i = wickPoint (q i) := rfl

theorem Z_wickRotate (hq : q ∈ orderedPositiveTimeRegion 2 n) (i : Fin n) (x : GNS.space R) :
    Z R (wickRotate q i) x = GNS.translation R (join 0 (foot (q i)))
      ((timeHeat R).T (q i 0) x) :=
  Z_wick R (a := q i) (hq i).1.le x

theorem Z_wickRotate_sub (hq : q ∈ orderedPositiveTimeRegion 2 n) (hij : i < j)
    (x : GNS.space R) :
    Z R (wickRotate q j - wickRotate q i) x =
      GNS.translation R (join 0 (foot (q j) - foot (q i)))
        ((timeHeat R).T (q j 0 - q i 0) x) :=
  Z_wick_sub R (a := q i) (b := q j) ((hq i).2 j hij).le x

theorem Z_wick_after (p : PointC) (hq : q ∈ orderedPositiveTimeRegion 2 n) (i : Fin n)
    (hi : i.val+1 < n) (x : GNS.space R) :
    Z R (after p (wickRotate q) i) x =
      GNS.translation R (join 0 (foot (q ⟨i.val+1,hi⟩) - foot (q i)))
        ((timeHeat R).T (q ⟨i.val+1,hi⟩ 0 - q i 0) x) := by
  rw [after, dite_eq_left hi]
  exact Z_wickRotate_sub R hq (show i < ⟨i.val+1,hi⟩ from Nat.lt_succ_self _) x

theorem wick_after_region (hp : z ∈ region) (hq : q ∈ orderedPositiveTimeRegion 2 n) (i : Fin n) :
    after z (wickRotate q) i ∈ region :=
  after_region hp (IsingI.wickRotate_mem_forwardTube hq) i

end StressTensor.IsingIII.RealTime.Tube
end
