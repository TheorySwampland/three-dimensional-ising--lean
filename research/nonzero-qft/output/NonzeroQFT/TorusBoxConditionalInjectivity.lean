module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Data.ZMod.Basic

/-! The reduction of integer lattice sites to the dyadic torus is injective on
any cube whose coordinate diameter is smaller than the period. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Reduce each coordinate of an integer site modulo the dyadic period. -/
def torusBoxMap (k : ℕ) (x : Site) : Fin 3 → ZMod (2 ^ (k + 2)) :=
  fun i => (x i : ZMod _)

theorem torusMap_injectiveOn_box (r k : ℕ) (h : 2 * r < 2 ^ (k + 2)) :
    Set.InjOn (torusBoxMap k) (↑(box r) : Set Site) := by
  intro x hx y hy hxy
  have hperiod : (↑(2 * r : ℕ) : ℤ) < ↑(2 ^ (k + 2) : ℕ) := by exact_mod_cast h
  simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy
  funext i
  have hcast : (x i : ZMod (2 ^ (k + 2))) = (y i : ZMod (2 ^ (k + 2))) := congrFun hxy i
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  apply (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd ?_)).symm
  rw [abs_lt]
  obtain ⟨hxl, hxu⟩ := hx i
  obtain ⟨hyl, hyu⟩ := hy i
  push_cast at hperiod
  omega

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
