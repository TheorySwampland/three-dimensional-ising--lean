module

public import StressTensor.IsingIII.DoubleCone.Delay.Buffer
public import StressTensor.IsingIII.DoubleCone.Boundary.Basic
import Mathlib.Tactic.Module

/-! A compact homotopy between vertical image points and the images
of vertical points, staying inside the ordered tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter Set QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (time)
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Tube
open ComplexChart
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Point 2)} {c : Fin n → ℝ}

def verticalPoints (c : Fin n → ℝ) (e : ℝ) (X : Config 2 n) : ComplexConfig 2 n :=
  fun i => shifted (X i) (e * c i)

/-- At s = 0 the image positions have vertical shifts. At s = 1 the
source positions have vertical shifts and are then mapped by gC. -/
def sweep (c : Fin n → ℝ) (p : Boundary.Param n) : ComplexConfig 2 n :=
  fun i => gC (shifted (p.2.2 i) (p.1 * p.2.1 * c i)) + Kernel.delay (p.1 * (1 - p.2.1) * c i)

theorem sweep_zero (c : Fin n → ℝ) (e : ℝ) (X : Config 2 n) :
    sweep c (e,0,X) = verticalPoints c e (g ∘ X) := by
  funext i
  simp only [sweep, mul_zero, zero_mul, shifted_zero, gC_real, sub_zero, mul_one]
  rfl

theorem sweep_one (c : Fin n → ℝ) (e : ℝ) (X : Config 2 n) :
    sweep c (e,1,X) = gC ∘ verticalPoints c e X := by
  funext i
  simp only [sweep, mul_one, sub_self, mul_zero, zero_mul, Kernel.delay_zero, add_zero]
  rfl

theorem sweep_base (c : Fin n → ℝ) (s : ℝ) (X : Config 2 n) :
    sweep c (0,s,X) = realPoint ∘ g ∘ X := by
  funext i
  simp only [sweep, zero_mul, shifted_zero, gC_real, Kernel.delay_zero, add_zero]
  rfl

structure Margin (z : ComplexConfig 2 n) (e : ℝ) : Prop where
  first : ∀ i, z i - Kernel.delay (2 * e) ∈ closed
  gap : ∀ {i j}, i < j → z j - z i - Kernel.delay (2 * e) ∈ closed

theorem Margin.fits {z : ComplexConfig 2 n} {e : ℝ} (hz : Margin z e) : Kernel.Fits z e :=
  fun _ _ => hz.gap (by exact Nat.lt_succ_self _)

theorem Margin.positive {z : ComplexConfig 2 n} {e : ℝ} (hz : Margin z e) (he : 0 < e) (i : Fin n) :
    z i ∈ region := by
  have hs := region_add (Kernel.delay_region (mul_pos zero_lt_two he)) (hz.first i)
  rwa [add_sub_cancel] at hs

theorem imag_delay (t : ℝ) : imagPart (Kernel.delay t) = t • time := by
  rw [Kernel.delay, timeAxis, imagPart_ray, vertical_im]

theorem imag_shifted (x : Point 2) (u : ℝ) : imagPart (shifted x u) = u • time := by
  rw [shifted, imagPart_add, imagPart_real, zero_add, imag_delay]

theorem imag_sweep (c : Fin n → ℝ) (e s : ℝ) (X : Config 2 n) (i : Fin n) :
    imagPart (sweep c (e,s,X) i) =
      (e*s) • direction (X i) (e*s) (c i) + (e*(1-s)*c i) • time := by
  rw [sweep, imagPart_add, velocity_eq, imag_delay, direction, smul_smul]

private theorem blend {a e s : ℝ} {v : Point 2}
    (hv : v - (4 : ℝ) • time ∈ openFutureCone 2) (ha : 4 < a)
    (he : 0 < e) (hs : s ∈ Icc (0 : ℝ) 1) :
    (e*s) • v + (e*(1-s)*a) • time - (2*e) • time ∈ closedFutureCone 2 := by
  have h₁ := UniqueCFT.Diamond.Future.closed_smul (x := v - (4 : ℝ) • time)
    ⟨hv.1.le,hv.2.le⟩ (mul_nonneg he.le hs.1)
  have h₂ : 0 ≤ e * ((1-s) * (a-4) + 2) :=
    mul_nonneg he.le (add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2)
      (sub_nonneg.mpr ha.le)) zero_le_two)
  have ht : time ∈ closedFutureCone 2 := ⟨time_future.1.le,time_future.2.le⟩
  convert future_add h₁ (UniqueCFT.Diamond.Future.closed_smul ht h₂) using 1
  module

private theorem margin_of_imag {z : ComplexConfig 2 n} {e : ℝ}
    (hi : ∀ i, imagPart (z i) - (2*e) • time ∈ closedFutureCone 2)
    (hg : ∀ i j, i < j →
      imagPart (z j) - imagPart (z i) - (2*e) • time ∈ closedFutureCone 2) :
    Margin z e := by
  constructor
  · intro i
    change imagPart (z i) - imagPart (Kernel.delay (2*e)) ∈ closedFutureCone 2
    rw [imag_delay]
    exact hi i
  · intro i j hij
    change imagPart (z j) - imagPart (z i) - imagPart (Kernel.delay (2*e)) ∈ closedFutureCone 2
    rw [imag_delay]
    exact hg i j hij

theorem Ordered.vertical (ho : Ordered K c) {e : ℝ} (he : 0 < e) (X : Config 2 n) :
    Margin (verticalPoints c e X) e := by
  have ht : time ∈ closedFutureCone 2 := ⟨time_future.1.le,time_future.2.le⟩
  apply margin_of_imag
  · intro i
    rw [verticalPoints, imag_shifted, ← sub_smul]
    exact UniqueCFT.Diamond.Future.closed_smul ht (by nlinarith [ho.first i])
  · intro i j hij
    simp only [verticalPoints, imag_shifted, ← sub_smul]
    exact UniqueCFT.Diamond.Future.closed_smul ht (by nlinarith [ho.gap hij])

theorem Safe.sweep_margin {b e s : ℝ} (h : Safe K c b) (he : e ∈ Ioc 0 b)
    (hs : s ∈ Icc (0 : ℝ) 1) {X : Config 2 n} (hx : ∀ i, X i ∈ K) :
    Margin (sweep c (e,s,X)) e := by
  have hq : e*s ∈ Icc 0 b :=
    ⟨mul_nonneg he.1.le hs.1, (mul_le_of_le_one_right he.1.le hs.2).trans he.2⟩
  apply margin_of_imag
  · intro i
    rw [imag_sweep]
    exact blend (h.initial _ hq i _ (hx i)) (h.heights.first i) he.1 hs
  · intro i j hij
    rw [imag_sweep, imag_sweep, add_sub_add_comm, ← smul_sub, ← sub_smul, ← mul_sub]
    exact blend (h.gap _ hq hij _ (hx i) _ (hx j)) (h.heights.gap hij) he.1 hs

#check @sweep_zero
#print axioms sweep_zero
#check @sweep_one
#print axioms sweep_one
#check @sweep_base
#print axioms sweep_base
#check @Margin.fits
#print axioms Margin.fits
#check @Margin.positive
#print axioms Margin.positive
#check @imag_sweep
#print axioms imag_sweep
#check @Ordered.vertical
#print axioms Ordered.vertical
#check @Safe.sweep_margin
#print axioms Safe.sweep_margin

end StressTensor.IsingIII.DoubleCone.Delay
end
