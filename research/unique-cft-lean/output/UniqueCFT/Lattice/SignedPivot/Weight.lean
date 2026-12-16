module

public import UniqueCFT.Lattice.Fusion.Terminal
public import UniqueCFT.Lattice.Mixing.Block
import Mathlib.Tactic.Positivity

/-! Contracting the positive and negative classes of two patterns leaves
a common multiplicity independent of the four terminal signs. This is
valid even when some classes are empty. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent IsingI.Harnack Fusion Mixing

open scoped Classical
variable {V E : Type} [DecidableEq V] {U W : Finset V}

abbrev Labels (U W : Finset V) := (↥U → Bool) × (↥W → Bool)

private def put (σ : V → Bool) (p : Labels U W) (x : V) : Bool :=
  if hx : x ∈ U then p.1 ⟨x,hx⟩ else if hx : x ∈ W then p.2 ⟨x,hx⟩ else σ x

private def get (U W : Finset V) (σ : V → Bool) : Labels U W :=
  (fun i => σ i.val, fun j => σ j.val)

private lemma get_put (hd : Disjoint U W) (σ : V → Bool) (p : Labels U W) :
    get U W (put σ p) = p := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp [get, put]
  simp [get, put, Finset.disjoint_left.mp hd.symm j.property]

private def exchange (hd : Disjoint U W) : Equiv.Perm ((V → Bool) × Labels U W) :=
  Function.Involutive.toPerm (fun p => (put p.1 p.2, get U W p.1)) (by
    intro p
    refine Prod.ext (funext fun i => ?_) (get_put hd p.1 p.2)
    by_cases hi : i ∈ U <;> by_cases hj : i ∈ W <;> simp [put, get, hi, hj])

variable [Fintype V] [Fintype E]

private lemma put_sum (hd : Disjoint U W) (J : V → V → ℝ) (p : Labels U W) :
    (∑ σ, DSS.mass J 0 (put σ p)) =
      (Fintype.card (Labels U W) : ℝ) * blockWeight J 0 U W p.1 p.2 := by
  have h := Equiv.sum_comp (exchange hd)
    (fun t => if get U W t.1 = p then DSS.mass J 0 t.1 else 0)
  have he (σ : V → Bool) (v : Labels U W) :
      exchange hd (σ,v) = (put σ v, get U W σ) := rfl
  simp only [Fintype.sum_prod_type, he, get_put hd, Fintype.sum_ite_eq', Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h
  refine h.trans (congrArg (_ * ·) ?_)
  unfold blockWeight
  refine Finset.sum_congr (by ext; simp) fun σ _ => ?_
  simp only [get, Prod.ext_iff]

/-- The four terminal spins, with the inner pair indexed by true. -/
def marks (a c b d : V) (σ : V → Bool) (k : Terminal) : Bool :=
  if k.1 then (if k.2 then σ a else σ c) else if k.2 then σ b else σ d

def atom (J : V → V → ℝ) (a c b d : V) (t : Terminal → Bool) : ℝ :=
  DSS.average J 0 (fun σ => if marks a c b d σ = t then 1 else 0)

def multiplicity (g : Graph V E) (U W : Finset V) (u : ↥U → Bool) (v : ↥W → Bool) :=
  (Fintype.card (Labels U W) : ℝ) / DSS.part (coupling (wire g U W u v)) 0

theorem multiplicity_pos (g : Graph V E) (U W : Finset V) (u : ↥U → Bool) (v : ↥W → Bool) :
    0 < multiplicity g U W u v :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) (DSS.part_pos _ _)

theorem wire_atom (g : Graph V E) (hd : Disjoint U W) (u : ↥U → Bool) (v : ↥W → Bool)
    (t : Terminal → Bool) :
    atom (coupling (wire g U W u v)) (.inr (true,true)) (.inr (true,false))
      (.inr (false,true)) (.inr (false,false)) t =
      multiplicity g U W u v * blockWeight (coupling g) 0 U W
        (fun x => t (true, u x)) (fun y => t (false, v y)) := by
  let e := (Equiv.sumArrowEquivProdArrow V Terminal Bool).symm
  have he (σ : V → Bool) (k : Terminal → Bool) :
      marks (.inr (true,true)) (.inr (true,false))
        (.inr (false,true)) (.inr (false,false)) (e (σ,k)) = k := by
    funext i
    rcases i with ⟨_|_,_|_⟩ <;> rfl
  have hm (σ : V → Bool) : e (σ,t) ∘ terminalMap U W u v =
      put σ (⟨fun x => t (true, u x), fun y => t (false, v y)⟩ : Labels U W) := by
    funext x
    by_cases hx : x ∈ U <;> by_cases hy : x ∈ W <;>
      simp [e, terminalMap, put, hx, hy]
  have heq (i j : Fintype (V ⊕ Terminal → Bool)) :
      @Finset.univ _ i = @Finset.univ _ j := by rw [Subsingleton.elim i j]
  rw [atom, DSS.average, heq _ inferInstance, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [he, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', mass_wire, hm]
  rw [put_sum hd, multiplicity, div_mul_eq_mul_div]

end UniqueCFT.SignedPivot
end
