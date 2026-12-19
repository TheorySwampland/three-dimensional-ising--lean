module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Chain.Cuts
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Chain
import Mathlib.Data.List.OfFn

/-! Ordered products of operators between consecutive cuts. Joining two
chains at a common cut preserves the left-to-right order of the factors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open QFTInfra.Foundation
open RealTime.Chain (Between)

variable {H : Type*} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : Λ → (q : Point 2) → {a b : ℝ} → a < q 0 → q 0 < b → H →L[ℂ] H)
    {n m : ℕ}

/-- Each letter uses its position and the two bounding cuts. -/
def chainProduct (l : Fin n → Λ) (X : Config 2 n) (b : Fin (n+1) → ℝ)
    (hb : Between X (Equiv.refl _) b) : H →L[ℂ] H :=
  (List.ofFn fun i : Fin n => F (l i) (X i) (hb i).1 (hb i).2).prod

private theorem chainFactor_eq {l k : Λ} {x y : Point 2} {a b c d : ℝ}
    (hl : l = k) (hx : x = y) (ha : a = c) (hb : b = d)
    (hx₁ : a < x 0) (hx₂ : x 0 < b) (hy₁ : c < y 0) (hy₂ : y 0 < d) :
    F l x hx₁ hx₂ = F k y hy₁ hy₂ := by
  subst k y c d
  rfl

/-- No commutation or independence assumption on the operators is needed. -/
theorem chainProduct_append (l : Fin n → Λ) (k : Fin m → Λ)
    {X : Config 2 n} {Y : Config 2 m} {b : Fin (n+1) → ℝ} {c : Fin (m+1) → ℝ}
    (hb : Between X (Equiv.refl _) b) (hc : Between Y (Equiv.refl _) c)
    (he : b (Fin.last n) = c 0) :
    chainProduct F (Fin.append l k) (Fin.append X Y) (cuts_join b c) (between_join hb hc he) =
      chainProduct F l X b hb * chainProduct F k Y c hc := by
  unfold chainProduct
  rw [← List.prod_append, ← List.ofFn_fin_append]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext t
  have hd := between_join hb hc he
  refine Fin.addCases (fun i => ?_) (fun j => ?_) t
  · refine Eq.trans ?_ (Fin.append_left _ _ i).symm
    exact chainFactor_eq F (Fin.append_left l k i) (Fin.append_left X Y i)
      (cuts_join_left he i).1 (cuts_join_left he i).2
      (hd (i.castAdd m)).1 (hd (i.castAdd m)).2 (hb i).1 (hb i).2
  · refine Eq.trans ?_ (Fin.append_right _ _ j).symm
    exact chainFactor_eq F (Fin.append_right l k j) (Fin.append_right X Y j)
      (cuts_join_right he j).1 (cuts_join_right he j).2
      (hd (j.natAdd n)).1 (hd (j.natAdd n)).2 (hc j).1 (hc j).2

theorem chainProduct_empty (l : Fin 0 → Λ) (X : Config 2 0) (b : Fin 1 → ℝ)
    (hb : Between X (Equiv.refl _) b) : chainProduct F l X b hb = 1 := rfl

theorem chainProduct_single (l : Fin 1 → Λ) (X : Config 2 1) (b : Fin 2 → ℝ)
    (hb : Between X (Equiv.refl _) b) :
    chainProduct F l X b hb = F (l 0) (X 0) (hb 0).1 (hb 0).2 := by
  rw [chainProduct, List.ofFn_succ, List.ofFn_zero, List.prod_singleton]

theorem chainProduct_pair (l : Fin 2 → Λ) (X : Config 2 2) (b : Fin 3 → ℝ)
    (hb : Between X (Equiv.refl _) b) :
    chainProduct F l X b hb =
      F (l 0) (X 0) (hb 0).1 (hb 0).2 * F (l 1) (X 1) (hb 1).1 (hb 1).2 := by
  rw [chainProduct, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_nil]
  exact congrArg (F (l 0) (X 0) (hb 0).1 (hb 0).2 * ·) (mul_one _)

#check @cuts_join_left
#check @cuts_join_right
#check @between_join
#check @List.ofFn_fin_append
#check @chainProduct
#print axioms chainProduct
#check @chainProduct_append
#print axioms chainProduct_append
#check @chainProduct_empty
#print axioms chainProduct_empty
#check @chainProduct_single
#print axioms chainProduct_single
#check @chainProduct_pair
#print axioms chainProduct_pair

end StressTensor.IsingIII.OPE.Buffered.Tube
end
