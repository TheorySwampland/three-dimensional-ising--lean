module

public import IsingI.Barrier.Cut
public import IsingI.Barrier.Response
import IsingI.Harnack.Separator

/-!
# The point-to-point separator inequality

The finite extrema formulation requires positive internal correlations
on the separator. The terminal correlations may vanish, including when
the two terminals belong to disconnected components.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {a b : V} {F : Finset V}

/-- Inequality (11), with the cut supplied as an absence of positive paths
outside the separator. -/
theorem point_bound (hJ : ∀ i j, 0 ≤ J i j) (ha : a ∉ F) (hb : b ∉ F)
    (hs : ¬ Relation.ReflTransGen (bondOutside J (↑F : Set V)) a b)
    (hF : F.Nonempty) (hp : ∀ x ∈ F, ∀ y ∈ F, 0 < correlation J 0 x y) :
    correlation J 0 a b ≤
      2 * F.sup' hF (correlation J 0 a) * F.sup' hF (fun i => correlation J 0 i b) /
      (F ×ˢ F).inf' (hF.product hF) (fun p => correlation J 0 p.1 p.2) := by
  let q := (F ×ˢ F).inf' (hF.product hF) (fun p => correlation J 0 p.1 p.2)
  have hq : 0 < q := by
    apply (Finset.lt_inf'_iff _).mpr
    intro p h
    exact hp _ (Finset.mem_product.mp h).1 _ (Finset.mem_product.mp h).2
  rw [le_div_iff₀ hq, mul_comm]
  obtain ⟨i, hi⟩ := hF
  have hA := (correlation_nonneg hJ a i).trans (Finset.le_sup' (correlation J 0 a) hi)
  have hB := (correlation_nonneg hJ i b).trans
    (Finset.le_sup' (fun x => correlation J 0 x b) hi)
  refine Harnack.split_bound (F := (↑F : Set V)) response
    hJ ha hb ?_ hq hA hB ?_ ?_ ?_
  · refine ⟨{x | Relation.ReflTransGen (bondOutside J (↑F : Set V)) a x},
      .refl, hs, ?_⟩
    intro x y hx hy hx' hy'
    have hnone : ¬ (0 < J x y ∨ 0 < J y x) :=
      fun h => hy (Relation.ReflTransGen.tail hx ⟨hx', hy', h⟩)
    exact ⟨le_antisymm (le_of_not_gt fun h => hnone (.inl h)) (hJ x y),
      le_antisymm (le_of_not_gt fun h => hnone (.inr h)) (hJ y x)⟩
  · intro x hx y hy
    exact Finset.inf'_le (s := F ×ˢ F) (b := (x, y)) (fun p : V × V => correlation J 0 p.1 p.2)
      (Finset.mem_product.mpr (show (x, y).1 ∈ F ∧ (x, y).2 ∈ F from ⟨hx, hy⟩))
  · intro x hx
    exact Finset.le_sup' (correlation J 0 a) (show x ∈ F from hx)
  intro x hx
  rw [Harnack.correlation_symm J 0 b x]
  exact Finset.le_sup' (fun i => correlation J 0 i b) (show x ∈ F from hx)

end IsingI.Barrier
