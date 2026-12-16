module

public import UniqueCFT.Lattice.Contact.Chart
import Mathlib.Tactic.Ring

/-! Two copies of the same finite graph with a sitewise nonnegative
interaction between the layers. The interaction is counted once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

variable {V : Type*} {J : V → V → ℝ} {k : V → ℝ}
    {a : Site → V} {o : Site} {R : ℕ} {x : V}

/-- The two embeddings of the physical sites into the two layers. -/
def sheet (b : Bool) : V ↪ Bool × V where
  toFun x := (b, x)
  inj' _ _ h := congrArg Prod.snd h

/-- Lift an exterior vertex to either layer. -/
theorem Outside.sheet (hx : Outside a o R x) (b c : Bool) :
    Outside (fun i => (b, a i)) o R (c, x) :=
  fun i hi he => hx i hi (congrArg Prod.snd he)

variable [DecidableEq V]

/-- Directed coupling of the two-layer graph, with the interaction
between replicas always directed from true to false. -/
def layer (J : V → V → ℝ) (k : V → ℝ) (p q : Bool × V) : ℝ :=
  if p.1 = q.1 then J p.2 q.2 else
    if p.2 = q.2 ∧ p.1 = true then k p.2 else 0

theorem layer_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hk : 0 ≤ k) (p q : Bool × V) :
    0 ≤ layer J k p q :=
  ite_nonneg (hJ _ _) (ite_nonneg (hk _) le_rfl)

/-- The two replicas remain complete ordinary windows whenever the
interlayer coupling vanishes there. -/
theorem Intact.layer (H : Intact J a o R) (hk : ∀ i, latticeRadius (i - o) ≤ R → k (a i) = 0)
    (b : Bool) : Intact (Contact.layer J k) (fun i => (b, a i)) o R := by
  refine ⟨fun i j hi hj he => H.inj i j hi hj (congrArg Prod.snd he), ?_, ?_⟩
  · intro i j hi hj
    simpa only [Contact.layer, ↓reduceIte] using H.edge i j hi hj
  · rintro i hi ⟨c, y⟩ hout
    by_cases hc : b = c
    · subst c
      simpa only [Contact.layer, ↓reduceIte] using
        H.local_edge i hi y (fun j hj he => hout j hj (congrArg (Prod.mk b) he))
    · by_cases hy : y = a i
      · subst y
        simp [Contact.layer, hc, Ne.symm hc, hk i hi.le]
      · simp [Contact.layer, hc, Ne.symm hc, hy, Ne.symm hy]

/-- Exact Gibbs factorization for two spins with an overlap field. -/
theorem mass_layer [Fintype V] (J : V → V → ℝ) (k : V → ℝ) (σ τ : V → Bool) :
    mass (layer J k) 0 (fun p => if p.1 then σ p.2 else τ p.2) =
      mass J 0 σ * mass J 0 τ * Real.exp (∑ v, k v * sgn (σ v) * sgn (τ v)) := by
  simp only [mass, ← Real.exp_add]
  apply congrArg Real.exp
  simp only [hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type, Fintype.sum_bool, layer, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, and_true, and_false, ite_mul, Fintype.sum_ite_eq, Finset.sum_add_distrib]
  ring

end UniqueCFT.Contact
end
