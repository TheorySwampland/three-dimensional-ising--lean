module

public import UniqueCFT.Lattice.Report.Spatial.TableAverage
public import UniqueCFT.Lattice.Report.Spatial.CubeInduction
import Mathlib.Tactic.Module

/-! If a reading is fixed by the discrete generators in a quotient,
the invariant representative and the original reading differ by
an element of the same submodule. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.MenuAction

open QFTModel.Ising3D Null
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {A : Type} [CommRing A] [Algebra ℝ A]
    (G : MenuAction Cube.action P.menu)
    (V : Submodule A (Arc.Local A P.menu.A))
    (x : Arc.Local A P.menu.A)
    (hp : ∀ g y, y ∈ V → (Cube.action.reading G.act g).baseChange A y ∈ V)
    (ha : ∀ i, (Cube.action.reading G.act (Cube.axisReflection i)).baseChange A x - x ∈ V)
    (he : ∀ i j, i ≠ j →
      (Cube.action.reading G.act (Cube.exchange i j)).baseChange A x - x ∈ V)

include hp ha he

theorem reading_sub (g : Cube) :
    (Cube.action.reading G.act g).baseChange A x - x ∈ V := by
  induction g using Cube.induction with
  | h1 =>
    have h : Cube.action.reading G.act 1 = LinearMap.id := by
      apply LinearMap.ext
      intro f
      refine Subtype.ext (funext fun z => ?_)
      rw [Action.reading_apply,Action.transport_one,LinearMap.id_apply]
    rw [h,LinearMap.baseChange_id,LinearMap.id_apply,sub_self]
    exact V.zero_mem
  | hA i => exact ha i
  | hE i j hij => exact he i j hij
  | hm g k h₁ h₂ =>
    have h : Cube.action.reading G.act (g*k) =
        (Cube.action.reading G.act k).comp (Cube.action.reading G.act g) := by
      apply LinearMap.ext
      intro f
      refine Subtype.ext (funext fun z => ?_)
      rw [LinearMap.comp_apply,Action.reading_apply,Action.reading_apply,
        Action.reading_apply,Action.transport_mul]
    have ht := V.add_mem (hp k _ h₁) h₂
    rw [map_sub,sub_add_sub_cancel] at ht
    rw [h,LinearMap.baseChange_comp,LinearMap.comp_apply]
    exact ht

theorem tableAverage_sub
    (hs : (tableSpin P.menu.flip).baseChange A x - x ∈ V) :
    G.tableAverage.baseChange A x - x ∈ V := by
  have hv : Arc.spinAverage P.menu.flip x - x ∈ V := by
    convert V.smul_of_tower_mem (1/2:ℝ) hs using 1
    rw [Arc.spinAverage]
    module
  have hs' (g : Cube) :
      (Cube.action.reading G.act g).baseChange A (Arc.spinAverage P.menu.flip x) - x ∈ V := by
    have ht := V.add_mem (hp g _ hv) (G.reading_sub V x hp ha he g)
    rwa [map_sub,sub_add_sub_cancel] at ht
  rw [G.tableAverage_base]
  have ht := V.smul_of_tower_mem (Fintype.card Cube:ℝ)⁻¹
    (V.sum_mem (t := Finset.univ) fun g _ => hs' g)
  rwa [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀
      (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card Cube:ℝ) ≠ 0)] at ht

end UniqueCFT.Report.Spatial.MenuAction
end
