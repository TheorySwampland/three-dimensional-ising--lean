module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Pair.Limit
public import StressTensor.IsingIII.RadialSpin.Pseudo.Basic
import Mathlib.Data.List.Pairwise

/-! From vanishing annular insertions to arbitrary lists of disjoint
orbit pairs for two states in the full double-mirror character. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Orbit
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y u : Space μ} {r : Realization ν p b μ} {seed : Seed}

theorem pairs_of_vanish (hL : Cone.Loading r seed) (hP : Cone.Products μ seed) (ht : 0 ≤ t)
    (hx : Third hμ hcf x) (hy : Third hμ hcf y)
    (hz : ∀ J : TemperedField → ℝ, Cone.Middle r Δ t J → MemLp J 2 μ.toMeasure →
      Cone.sandwich hcf.1 t x y J = 0)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Shear.Element.point hμ hcf.1 u)) :
    Separation.pairs (Shear.Element.matrix hμ hcf.1 x y u) (Cone.region t) := by
  intro l hw ha
  let d := fun i => (l.get i).1
  let z := fun i => (l.get i).2
  have hd i : d i ≠ 0 := (hw _ (l.get_mem i)).1
  have hr i : z i ∈ Cone.region t := (hw _ (l.get_mem i)).2
  have hp : Pairwise fun i j => Separation.Apart (z i) (z j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ha.rel_get_of_lt h
    · exact fun g e he => ha.rel_get_of_lt h e g he.symm
  rw [← List.ofFn_getElem_eq_map]
  exact Pair.paired_zero hμ hcf hL hP ht hx.2 hy.2 hz hu hb hd hr hp

end StressTensor.IsingIII.RadialSpin.Pseudo
