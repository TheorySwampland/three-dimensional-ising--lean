module

public import StressTensor.Affine.Exchange.Order
public import StressTensor.Affine.Exchange.Bounds
public import StressTensor.Affine.Exchange.Shift

/-! Use a separate velocity origin for each physical increment. The only
translation left after the exact exchange is the difference of the two
origins in that pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Sharp (amplitude)
open scoped BigOperators

variable (ν : CriticalState) (ρ : RealTest) (A : Tensor) (R : ℝ)
    (m : Mode) (s t : ℕ) (G : Reading) (x y : Site)

def weight (x : Site) := ρ (latticePoint R⁻¹ x)

def motion (x : Site) : Speed := weight ρ R x • velocity A x

def term (x y : Site) :=
  comparison ν (outerBox R) s t (motion ρ A R) G m x y

def mainTerm (k : ℕ) (x y : Site) :=
  (weight ρ R x - weight ρ R y) *
    pairing ν (shiftReading y (entry ν m (box (4*k*t)) s t A (x-y))) G

theorem motion_split :
    motion ρ A R x - motion ρ A R y =
      (weight ρ R x - weight ρ R y) • velocity A y +
        weight ρ R x • (fun _ => velocity A x y) := by
  unfold motion
  conv_lhs => rw [velocity_shift A y x, smul_add]
  rw [sub_smul]
  abel

theorem residual_weight :
    residual ν (outerBox R) s t (motion ρ A R) G y =
      weight ρ R y * pairing ν (column ν (outerBox R)
        (level (label (outerBox R) t y) (low ν s t) (high ν s t))
        (origin (outerBox R) t y) (velocity A y)) G := by
  rw [residual, motion, map_smul, pairing_smul]

variable {G R ρ s t} {T : Finset Site}

theorem full_expected (hR : 0 < R) (hs : 0 < s) (hr : (s:ℝ) ≤ R/64)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1 / 8) (G : Reading) :
    full ν ρ A R s G = expected ν (outerBox R) s (motion ρ A R) G (amplitude ν s) := by
  rw [full_grid ν s A ρ hR hs (by linarith) hi, expected]
  refine Finset.expect_congr rfl (fun o _ => Finset.sum_congr rfl (fun j _ => ?_))
  let D := outerBox R
  let z := center D s o.val j
  have he := cell_smul ν D (strength ν s) (velocity A z) 0 (label D s o.val)
    (weight ρ R z) j
  rw [smul_zero] at he
  exact (congrArg (fun F => pairing ν F G) he |>.trans (pairing_smul ν _ _ _)).symm

theorem full_le (hw : Widths R s t)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1 / 8) (hg : SpinLocal T G) :
    |full ν ρ A R t G - full ν ρ A R s G| ≤
      |average .grid (outerBox R) s t (term ν ρ A R .grid s t G)| +
      |average .upgrade (outerBox R) s t (term ν ρ A R .upgrade s t G)| +
      |correction ν (outerBox R) s t (motion ρ A R) G| := by
  rw [full_expected ν A hw.pos hw.odd'.pos hw.small' hi,
    full_expected ν A hw.pos hw.odd.pos hw.small hi]
  exact order_le ν _ hw.odd.pos hw.odd'.pos (offset_mem hw.pos hw.small)
    (offset_mem hw.pos hw.small') hg

theorem term_pair (ρ : RealTest) (R : ℝ) (s t : ℕ) (hg : SpinLocal T G) :
    term ν ρ A R m s t G x y =
      weight ρ R x * pairing ν (mixed ν m (outerBox R) s t x y (velocity A x)) G -
      weight ρ R y * pairing ν (mixed ν m (outerBox R) s t x y (velocity A y)) G := by
  rw [term, comparison, map_sub,
    pairing_sub ν (mixed_local _ _ _ _ _ _ _ _) (mixed_local _ _ _ _ _ _ _ _) hg,
    motion, motion, map_smul, map_smul, pairing_smul, pairing_smul]

theorem term_split (ρ : RealTest) (R : ℝ) (s t : ℕ) (hg : SpinLocal T G) :
    term ν ρ A R m s t G x y =
      (weight ρ R x - weight ρ R y) *
        pairing ν (mixed ν m (outerBox R) s t x y (velocity A y)) G +
      weight ρ R x *
        pairing ν (mixed ν m (outerBox R) s t x y (fun _ => velocity A x y)) G := by
  rw [term, comparison, motion_split, map_add,
    pairing_add ν (mixed_local _ _ _ _ _ _ _ _) (mixed_local _ _ _ _ _ _ _ _) hg,
    map_smul, map_smul, pairing_smul, pairing_smul]

end StressTensor.Affine.Exchange
end
