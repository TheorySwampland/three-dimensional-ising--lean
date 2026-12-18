module

public import StressTensor.Route.Polynomial.Face
public import StressTensor.Mirror.Character
public import UniqueCFT.Lattice.Mirror.Translate
import Mathlib.Tactic.Abel

/-! All fixed positive lengths have the same lattice characters as the
corresponding radius-one template. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mirror (Character Frame)
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Mixing

theorem shift_J (h : ℕ) (d : Site) : shiftReading d (J h 0) = J h d := by
  funext σ
  have ha (x y : Site) : x + y + d = x + d + y := add_right_comm x y d
  have hs (x y : Site) : x - y + d = x + d - y := by abel
  simp only [shiftReading, J, bondDifference, bond, spinValue]
  simp only [ha, hs]
  simp only [zero_add]

theorem shift_Jface (h : ℕ) (d : Site) : shiftReading d (Jface h 0) = Jface h d := by
  funext σ
  have ha (x y : Site) : x + y + d = x + d + y := add_right_comm x y d
  have hs (x y : Site) : x - y + d = x + d - y := by abel
  simp only [shiftReading, Jface, faceAverage, faceDifference, spinValue]
  simp only [ha, hs]
  simp only [zero_add]

def xy (u v : ℤ) : Site := ![u,v,0]

theorem J_xy {h : ℕ} (hp : h ≠ 0) (σ : SpinConfiguration) :
    J h 0 σ =
      spinValue σ (xy h 0) * spinValue σ (xy (-(h : ℤ)) 0) -
        spinValue σ (xy 0 h) * spinValue σ (xy 0 (-(h : ℤ))) := by
  rw [J, ite_eq_right hp]
  congr 3 <;> ext d <;> fin_cases d <;> simp [xy]

theorem Jface_xy {h : ℕ} (hp : h ≠ 0) (σ : SpinConfiguration) :
    Jface h 0 σ =
      spinValue σ (xy h h) * spinValue σ (xy (-(h : ℤ)) (-(h : ℤ))) -
        spinValue σ (xy h (-(h : ℤ))) * spinValue σ (xy (-(h : ℤ)) h) := by
  simp only [Jface, ite_eq_right hp]
  congr 3 <;> ext d <;> fin_cases d <;> simp [xy]

theorem xy_mem {h : ℕ} {u v : ℤ} (hu : u.natAbs ≤ h) (hv : v.natAbs ≤ h) :
    xy u v ∈ box h := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  fin_cases i <;> simp [xy] <;> omega

theorem J_box (h : ℕ) : SpinLocal (box (max 1 h)) (J h 0) := by
  by_cases hp : h = 0
  · subst h
    exact Mirror.diagonal_local
  intro σ τ e
  have hs (u v : ℤ) (hu : u.natAbs ≤ max 1 h) (hv : v.natAbs ≤ max 1 h) :
      spinValue σ (xy u v) = spinValue τ (xy u v) := by
    rw [spinValue, spinValue, e _ (xy_mem hu hv)]
  rw [J_xy hp, J_xy hp]
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
  all_goals apply hs <;> omega

theorem Jface_box (h : ℕ) : SpinLocal (box (max 1 h)) (Jface h 0) := by
  by_cases hp : h = 0
  · subst h
    exact Mirror.face_local
  intro σ τ e
  have hs (u v : ℤ) (hu : u.natAbs ≤ max 1 h) (hv : v.natAbs ≤ max 1 h) :
      spinValue σ (xy u v) = spinValue τ (xy u v) := by
    rw [spinValue, spinValue, e _ (xy_mem hu hv)]
  rw [Jface_xy hp, Jface_xy hp]
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
  all_goals apply hs <;> omega

private theorem site_spin (a : Cube) (σ : SpinConfiguration) (x : Site) :
    spinValue (σ ∘ a.site) x = spinValue σ (a.site x) := rfl

theorem tilted_xy (u v : ℤ) : Frame.tilted.first.site (xy u v) = xy (-v) (-u) := by
  ext i
  fin_cases i <;> simp [Frame.first, Cube.site_apply, Cube.sign, Equiv.swap_apply_def, xy]

theorem exchange_xy (u v : ℤ) : (Cube.exchange 0 1).site (xy u v) = xy v u := by
  ext i
  fin_cases i <;> simp [Cube.exchange, Cube.site_apply, Cube.sign, Equiv.swap_apply_def, xy]

theorem flip0_xy (u v : ℤ) : (Cube.axisReflection 0).site (xy u v) = xy (-u) v := by
  ext i
  fin_cases i <;> simp [Cube.axisReflection, Cube.site_apply, Cube.sign, xy]

theorem flip1_xy (u v : ℤ) : (Cube.axisReflection 1).site (xy u v) = xy u (-v) := by
  ext i
  fin_cases i <;> simp [Cube.axisReflection, Cube.site_apply, Cube.sign, xy]

theorem flip2_xy (u v : ℤ) : (Cube.axisReflection 2).site (xy u v) = xy u v := by
  ext i
  fin_cases i <;> simp [Cube.axisReflection, Cube.site_apply, Cube.sign, xy]

theorem J_character (h : ℕ) : Character .tilted (J h 0) := by
  by_cases hp : h = 0
  · subst h
    exact Mirror.diagonal_character
  constructor
  · intro σ
    simp only [J_xy hp, flip_spin, neg_mul_neg]
  · intro σ
    simp only [J_xy hp, site_spin, tilted_xy, neg_zero, neg_neg]
    ring
  · intro σ
    simp only [J_xy hp, site_spin, Frame.second, exchange_xy]
    ring
  · intro σ
    simp only [J_xy hp, site_spin, flip2_xy]
  · intro σ
    simp only [J_xy hp, site_spin, Frame.swap, flip1_xy, neg_zero, neg_neg]
    ring

theorem Jface_character (h : ℕ) : Character .axis (Jface h 0) := by
  by_cases hp : h = 0
  · subst h
    exact Mirror.face_character
  constructor
  · intro σ
    simp only [Jface_xy hp, flip_spin, neg_mul_neg]
  · intro σ
    simp only [Jface_xy hp, site_spin, Frame.first, flip0_xy, neg_neg]
    ring
  · intro σ
    simp only [Jface_xy hp, site_spin, Frame.second, flip1_xy, neg_neg]
    ring
  · intro σ
    simp only [Jface_xy hp, site_spin, flip2_xy]
  · intro σ
    simp only [Jface_xy hp, site_spin, Frame.swap, exchange_xy]
    ring

end StressTensor.Route
end
