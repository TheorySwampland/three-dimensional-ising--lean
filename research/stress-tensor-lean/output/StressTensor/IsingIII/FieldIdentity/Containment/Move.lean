module

public import StressTensor.IsingIII.FieldIdentity.Containment.Axis
public import StressTensor.IsingIII.FieldIdentity.Cyclic.Main
public import StressTensor.IsingIII.StarCore.Interval.Boost
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Enclosing a compact wedge support in a single double cone -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.Foundation.Minkowski Matrix
open UniqueCFT.Modular.Bisognano
open RealTime.Schur (region motion)
open StarCore (interval)

theorem diamond_interval (p : Point 2) (r : ℝ) :
    diamond p r = interval (p - r • Diamond.time) (p + r • Diamond.time) := by
  ext x
  have hx : x - (p - r • Diamond.time) = (x - p) + r • Diamond.time := by abel
  have hy : p + r • Diamond.time - x = -(x-p) + r • Diamond.time := by abel
  simp only [diamond, interval, Set.mem_ofPred_eq, StarCore.Interval.future_iff,
    hx, hy, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Diamond.time_zero,
    show Diamond.time 1 = 0 from rfl, show Diamond.time 2 = 0 from rfl, smul_eq_mul,
    mul_one, mul_zero, add_zero, neg_sq]
  rw [← lt_sub_iff_add_lt, abs_lt]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem diamond_tips (p : Point 2) {r : ℝ} (hr : 0 < r) :
    p + r • Diamond.time - (p - r • Diamond.time) ∈ openFutureCone 2 := by
  have he : p + r • Diamond.time - (p - r • Diamond.time) =
      r • Diamond.time + r • Diamond.time := by abel
  simp only [he, StarCore.Interval.future_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Diamond.time_zero, show Diamond.time 1 = 0 from rfl, show Diamond.time 2 = 0 from rfl,
    mul_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Real.sqrt_zero]
  exact add_pos hr hr

theorem motion_future (e : Circle) (b x y : Point 2) :
    motion e b x - motion e b y ∈ openFutureCone 2 ↔ x - y ∈ openFutureCone 2 := by
  change SpatialRotation.physical e x + b - (SpatialRotation.physical e y + b) ∈ _ ↔ _
  rw [add_sub_add_right_eq_sub, ← map_sub]
  have ht (z : Point 2) : (SpatialRotation.matrix e *ᵥ z) 0 = z 0 := by
    simp [SpatialRotation.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  change (0 < (SpatialRotation.matrix e *ᵥ (x-y)) 0 ∧
    square (SpatialRotation.matrix e *ᵥ (x-y)) < 0) ↔ _
  rw [ht, StarCore.Interval.square_lorentz (SpatialRotation.proper e)]
  rfl

/-- A compact support in any physical wedge is contained in one
chronological interval still lying in that wedge. -/
theorem interval_in_wedge {e : Circle} {b : Point 2} {K : Set (Point 2)}
    (hc : IsCompact K) (hk : K ⊆ region e b) :
    ∃ p q : Point 2, q - p ∈ openFutureCone 2 ∧ K ⊆ interval p q ∧
      interval p q ⊆ region e b := by
  let T := motion e b
  have hw : T.symm '' K ⊆ {x : Point 2 | |x 0| < x 1} := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hk hx
    change |T.symm (T y) 0| < T.symm (T y) 1
    rw [T.symm_apply_apply]
    exact wedge_mem.mp hy
  obtain ⟨p,r,hr,hi,he⟩ := diamond_in_right (hc.image T.symm.continuous) hw
  rw [diamond_interval] at hi he
  refine ⟨T (p - r • Diamond.time), T (p + r • Diamond.time),
    (motion_future e b _ _).mpr (diamond_tips p hr), ?_⟩
  rw [← StarCore.Interval.image T T.surjective (motion_future e b)]
  constructor
  · intro x hx
    exact ⟨T.symm x, hi ⟨x,hx,rfl⟩, T.apply_symm_apply x⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x, wedge_mem.mpr (he hx), rfl⟩

end StressTensor.IsingIII.FieldIdentity
