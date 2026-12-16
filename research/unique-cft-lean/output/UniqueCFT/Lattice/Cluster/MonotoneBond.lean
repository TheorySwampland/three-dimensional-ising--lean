module

public import UniqueCFT.Lattice.Cluster.MonotoneSpin
public import UniqueCFT.Lattice.Mixing.Expansion
import NonGaussianQFT.Current.Split

/-!
# Holley's lattice condition for bond weights

The smaller domain may carry weaker homogeneous spin constraints. Keeping
the closed-edge factors in the product avoids division by bond weights
when some couplings vanish.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type}

/-- Independent wiring within each of two vertex sets. -/
def fkWired (U W : Finset V) (σ : V → Bool) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, σ x = σ y) ∧ (∀ x ∈ W, ∀ y ∈ W, σ x = σ y)

lemma fkWired_xorClosed (U W : Finset V) : XorClosed (fkWired U W) := by
  intro σ τ hσ hτ
  constructor
  · intro x hx y hy
    simp only [spinXor, hσ.1 x hx y hy, hτ.1 x hx y hy]
  · intro x hx y hy
    simp only [spinXor, hσ.2 x hx y hy, hτ.2 x hx y hy]

variable (g : Graph V E)

lemma fkAligned_xorClosed (B : Finset E) : XorClosed (fkAligned g B) := by
  intro σ τ hσ hτ e he
  simp only [spinXor, hσ e he, hτ e he]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Unnormalized bond mass after imposing the spin constraint `P`. -/
def fkWiredMass (D : Finset V) (P : (V → Bool) → Prop) (B : Finset E) : ℝ :=
  fkBond g D B * spinFraction (fun σ => fkAligned g B σ ∧ P σ)

/-- Constrained normalizer in fair-spin normalization. -/
def fkWiredZ (D : Finset V) (P : (V → Bool) → Prop) : ℝ :=
  Graph.spinAvg fun σ => g.fieldWeight D 0 1 0 σ * (if P σ then 1 else 0)

lemma fkWiredMass_nonneg (D : Finset V) (P : (V → Bool) → Prop) (B : Finset E) :
    0 ≤ fkWiredMass g D P B := mul_nonneg (fkBond_nonneg g D B) (spinFraction_nonneg _)

lemma fkWiredMass_free (D : Finset V) (B : Finset E) :
    fkWiredMass g D (fun _ => True) B = fkMass g D B := by
  unfold fkWiredMass fkMass spinFraction
  congr 1
  apply congrArg Graph.spinAvg
  funext σ
  by_cases h : fkAligned g B σ <;> simp [h]

omit [DecidableEq E] in
lemma fkWiredZ_pos (D : Finset V) {P : (V → Bool) → Prop} (h : ∃ σ, P σ) :
    0 < fkWiredZ g D P := by
  obtain ⟨σ, hσ⟩ := h
  unfold fkWiredZ Graph.spinAvg Graph.fieldWeight
  refine div_pos (Finset.sum_pos' (fun τ _ => ?_) ⟨σ, Finset.mem_univ _, ?_⟩) (by positivity)
  · split <;> positivity
  · rw [ite_eq_left hσ, mul_one]
    exact Real.exp_pos _

lemma fkWiredMass_sum (D : Finset V) (P : (V → Bool) → Prop) :
    ∑ B ∈ (g.edges D).powerset, fkWiredMass g D P B = fkWiredZ g D P := by
  unfold fkWiredMass fkWiredZ spinFraction
  rw [fkExpansion]
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  apply congrArg Graph.spinAvg
  funext σ
  by_cases h : fkAligned g B σ <;> simp [h]

lemma fkWiredZ_free (D : Finset V) : fkWiredZ g D (fun _ => True) = g.Z D 0 := by
  rw [← fkWiredMass_sum, ← fkMass_sum]
  simp only [fkWiredMass_free]

omit [Fintype V] in
lemma fkBond_lattice {D D' : Finset V} (hD : D ⊆ D') {B : Finset E}
    (hB : B ⊆ g.edges D) (C : Finset E) :
    fkBond g D B * fkBond g D' C = fkBond g D (B ∩ C) * fkBond g D' (B ∪ C) := by
  simp only [fkBond, Graph.edges, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ B
  · have hd := g.mem_edges.mp (hB he)
    have hd' := g.mem_edges.mp (g.edges_mono hD (hB he))
    by_cases hc : e ∈ C <;> simp [he, hd, hd', hc, mul_comm]
  · simp [he]

/-- A pair of constraints may be transported by XOR on the intersection
and by imposing both constraints on the union. -/
lemma fkWiredMass_four {D D' : Finset V} (hD : D ⊆ D')
    {P Q R S : (V → Bool) → Prop} (hp : XorClosed P) (hq : XorClosed Q)
    (hr : ∀ σ τ, P σ → Q τ → R (spinXor σ τ))
    (hs : ∀ σ, P σ → Q σ → S σ) {B : Finset E} (hB : B ⊆ g.edges D) (C : Finset E) :
    fkWiredMass g D P B * fkWiredMass g D' Q C ≤
      fkWiredMass g D R (B ∩ C) * fkWiredMass g D' S (B ∪ C) := by
  unfold fkWiredMass
  rw [mul_mul_mul_comm, mul_mul_mul_comm (fkBond g D (B ∩ C)), fkBond_lattice g hD hB]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (fkBond_nonneg _ _ _) (fkBond_nonneg _ _ _))
  refine spinFraction_mul_le ((fkAligned_xorClosed g B).and hp)
    ((fkAligned_xorClosed g C).and hq) ?_ ?_
  · intro σ τ hσ hτ
    refine ⟨?_, hr σ τ hσ.2 hτ.2⟩
    intro e he
    obtain ⟨hb, hc⟩ := Finset.mem_inter.mp he
    simp only [spinXor, hσ.1 e hb, hτ.1 e hc]
  · intro σ hσ hσ'
    refine ⟨?_, hs σ hσ.2 hσ'.2⟩
    intro e he
    exact (Finset.mem_union.mp he).elim (hσ.1 e) (hσ'.1 e)

/-- The mixed lattice inequality for nested domains and nested systems
of homogeneous constraints. -/
lemma fkWiredMass_lattice {D D' : Finset V} (hD : D ⊆ D')
    {P Q : (V → Bool) → Prop} (hp : XorClosed P) (hq : XorClosed Q)
    (hqp : ∀ σ, Q σ → P σ) {B : Finset E} (hB : B ⊆ g.edges D) (C : Finset E) :
    fkWiredMass g D P B * fkWiredMass g D' Q C ≤
      fkWiredMass g D P (B ∩ C) * fkWiredMass g D' Q (B ∪ C) := by
  exact fkWiredMass_four g hD hp hq (fun σ τ hσ hτ => hp σ τ hσ (hqp τ hτ))
    (fun _ _ h => h) hB C

end UniqueCFT.Mixing

end
