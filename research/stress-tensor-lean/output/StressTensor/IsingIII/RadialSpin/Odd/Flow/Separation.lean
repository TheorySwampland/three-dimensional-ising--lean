module

public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Basic
public import StressTensor.IsingIII.WardCharge.Ward
public import UniqueCFT.Conformal.Radial.Space
import Mathlib.Tactic.NormNum

/-! Magnetic points on opposite sides of a fixed annulus remain distinct
from every stress insertion on the support of the dilation strain. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open QFTInfra.Foundation UniqueCFT.Radial WardCharge
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {χ : RealTest} {n m : ℕ} {y : Config 2 n} {z' : Config 2 m}

theorem flow_append_injective (hy : Function.Injective y) (hz : Function.Injective z')
    (hi : ∀ i, y i ∈ inside (1/16)) (ho : ∀ j, z' j ∈ outside 1) :
    Function.Injective (Fin.append y z') := by
  refine Fin.append_injective_iff.mpr ⟨hy, hz, fun i j => ?_⟩
  have h : radius (y i) < 1/16 := hi i
  exact fun he => ne_of_lt (h.trans ((show (1 : ℝ)/16 < 1 by norm_num).trans (ho j)))
    (congrArg radius he)

theorem flow_append_separated (hy : Function.Injective y) (hz : Function.Injective z')
    (hi : ∀ i, y i ∈ inside (1/16)) (ho : ∀ j, z' j ∈ outside 1)
    {x : Point 2} (hx : 1/8 < radius x ∧ radius x < 1/4) :
    IsSeparated (Fin.cons x (Fin.elim0 : Config 2 0)) (Fin.append y z') := by
  let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine separated_iff.mpr ⟨Function.injective_of_subsingleton _,
    flow_append_injective hy hz hi ho, ?_⟩
  intro i j
  rw [Subsingleton.elim i 0, Fin.cons_zero]
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    have h : radius (y j) < 1/16 := hi j
    exact fun he => ne_of_lt (h.trans ((show (1 : ℝ)/16 < 1/8 by norm_num).trans hx.1))
      (congrArg radius he.symm)
  | right j =>
    rw [Fin.append_right]
    exact fun he => ne_of_lt (hx.2.trans ((show (1 : ℝ)/4 < 1 by norm_num).trans (ho j)))
      (congrArg radius he)

theorem Cutoff.strain_support (hχ : Cutoff χ) (p : Point 2) :
    tsupport (DilationCharge.strainWindow χ p) ⊆ {x | 1/8 < radius x ∧ radius x < 1/4} := by
  intro x hx
  exact ⟨lt_of_not_ge fun h => outside_window p (hχ.one x h) hx,
    lt_of_not_ge fun h => outside_window p (hχ.zero x h) hx⟩

theorem flow_append_window (hχ : Cutoff χ) (hy : Function.Injective y)
    (hz : Function.Injective z') (hi : ∀ i, y i ∈ inside (1/16))
    (ho : ∀ j, z' j ∈ outside 1) :
    ∀ x ∈ tsupport (DilationCharge.strainWindow χ 0),
      IsSeparated (Fin.cons x (Fin.elim0 : Config 2 0)) (Fin.append y z') :=
  fun _ hx => flow_append_separated hy hz hi ho (hχ.strain_support 0 hx)

end StressTensor.IsingIII.RadialSpin.Odd
