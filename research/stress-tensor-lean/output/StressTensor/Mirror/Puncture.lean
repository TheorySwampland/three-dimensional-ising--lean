module

public import StressTensor.Separation.Rule
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Set.Finite.Lattice

/-! All four terms in one reflected magnetic sum admit a common finite
exceptional set. Besides zero and the orbits of spectators, only the
single point obtained by reflecting the fixed partner must be removed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror.Puncture

open Filter QFTInfra.Foundation StressTensor.Separation
open scoped Topology

variable {l : List (Point 2)} {D : Set (Point 2)} {z x : Point 2} {a : Fin 4}
    {E : MatrixElement}

def excluded (l : List (Point 2)) (a : Fin 4) (z : Point 2) : Set (Point 2) :=
  insert 0 (insert (act a z) (⋃ g : Fin 4, act g '' {p | p ∈ l}))

theorem finite (l : List (Point 2)) (a : Fin 4) (z : Point 2) :
    (excluded l a z).Finite :=
  ((Set.finite_iUnion fun g => l.finite_toSet.image (act g)).insert (act a z)).insert 0

theorem avoids (hw : Window D) (hl : ∀ u ∈ D, ∀ p ∈ l, Apart u p)
    (ha : a ≠ 0) (hz : z ∈ D) :
    D ⊆ (excluded l a z)ᶜ := by
  intro x hx he
  rcases Set.mem_insert_iff.mp he with he | he
  · exact (hw x hx).ne_zero he
  rcases Set.mem_insert_iff.mp he with he | he
  · have hm : act 0 x = act a z := by rwa [act_zero]
    by_cases h : x = z
    · rw [h] at hm
      exact ha ((hw z hz).orbit hm.symm)
    exact ((hw x hx).apart (hw z hz) h) 0 a hm
  obtain ⟨g, p, hp, he⟩ := Set.mem_iUnion.mp he
  exact hl x hx p hp 0 g (by rw [act_zero, he])

theorem away (hx : x ∈ (excluded l a z)ᶜ) (g : Fin 4) :
    act g x ≠ 0 ∧ act g x ∉ act (op g a) z :: l := by
  constructor
  · intro he
    have hu : act g (0 : Point 2) = 0 := by ext i; simp [act]
    exact hx (.inl (act_injective g (he.trans hu.symm)))
  intro he
  rcases List.mem_cons.mp he with he | he
  · rw [act_op] at he
    exact hx (.inr (.inl (act_injective g he)))
  exact hx (.inr (.inr (Set.mem_iUnion.mpr ⟨g, act g x, he, act_twice g x⟩)))

theorem analytic_act (g : Fin 4) (x : Point 2) : AnalyticAt ℝ (act g) x := by
  refine AnalyticAt.pi (f := fun i y => act g y i) fun i => ?_
  have h : AnalyticAt ℝ (fun y : Point 2 => y i) x :=
    (ContinuousLinearMap.proj i : Point 2 →L[ℝ] ℝ).analyticAt _
  unfold act
  split
  · exact h.neg
  exact h

def One (E : MatrixElement) : Prop :=
  ∀ (m : List (Point 2)) (y : Point 2), y ≠ 0 → y ∉ m →
    AnalyticAt ℝ (fun u => E (u :: m)) y

theorem extends_single (hs : Symmetric E) (hE : One E) (hw : Window D)
    (hl : ∀ u ∈ D, ∀ p ∈ l, Apart u p) (ha : a ≠ 0) (hz : z ∈ D) :
    Extends D (single (fun v => E (l ++ v)) a z) := by
  refine ⟨_, finite l a z, avoids hw hl ha hz, ?_⟩
  intro x hx
  apply (Complex.ofRealCLM.analyticAt _).comp
  refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 4))
    (f := fun g y => E (l ++ [act g y,act (op g a) z])) fun g _ => ?_
  obtain ⟨hn, hm⟩ := away hx g
  apply ((hE _ _ hn hm).comp (analytic_act g x)).congr
  exact Eventually.of_forall fun y => hs (List.perm_append_comm
    (l₁ := [act g y, act (op g a) z]) (l₂ := l))

end StressTensor.Mirror.Puncture
end
