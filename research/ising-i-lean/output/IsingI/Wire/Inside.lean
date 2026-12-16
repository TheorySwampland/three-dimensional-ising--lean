module

public import IsingI.Wire.Basic
public import IsingI.Wire.GKS
public import NonGaussianQFT.Grid.Domain

/-! The normalized current mass for a pair of parity insertions is unchanged
by embedding the domain as an induced subgraph of a larger lattice box. -/

@[expose] public section
noncomputable section
namespace IsingI.Wire

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Grid FiniteSpin

variable {S D : Finset Site}

/-- Include an induced region using the original lattice labels. -/
def inclusion (h : S ⊆ D) : ↥S ↪ ↥D where
  toFun x := ⟨x.val, h x.property⟩
  inj' _ _ he := Subtype.ext (congrArg (fun x : ↥D => x.val) he)

@[simp] theorem inclusion_val (h : S ⊆ D) (x : ↥S) : (inclusion h x).val = x.val := rfl

/-- Two products of spin signs correspond to the sum of the two sources,
including when some sites occur in both products. -/
theorem spin_sum_pair {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (T P Q : Finset V) :
    (∑ σ : V → Bool, boltzmann (g.edges T) (edgeExponents g.left g.right) g.coupling σ *
      ((∏ x ∈ P, sign (σ x)) * ∏ y ∈ Q, sign (σ y))) =
      (2 : ℝ) ^ Fintype.card V * g.Z T (src P + src Q) := by
  let deg (A : Finset V) : V → ℕ := ∑ x ∈ A, Pi.single x 1
  have hdeg (A : Finset V) (v : V) : (deg A v : ZMod 2) = src A v := by
    simp only [deg, src, Finset.sum_apply, Nat.cast_sum, Current.vertex,
      Pi.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have h := g.numerator_eq_Z T (deg P + deg Q)
  simp only [Pi.add_apply, Nat.cast_add, hdeg] at h
  change _ = (2 : ℝ) ^ Fintype.card V * g.Z T (src P + src Q) at h
  simpa only [numerator, monomial_add, deg, monomial_sum, RandomCurrent.monomial_single] using h

private def bondInclusion (h : S ⊆ D) : ↥(bonds S) ↪ ↥(bonds D) where
  toFun e := ⟨e.val, mem_bonds.mpr ⟨h (mem_bonds.mp e.property).1,
    h (mem_bonds.mp e.property).2⟩⟩
  inj' _ _ he := Subtype.ext (congrArg (fun e : ↥(bonds D) => e.val) he)

/-- Embedded spin weights ignore precisely the additional isolated vertices. -/
private theorem boltzmann_inside (h : S ⊆ D) (σ : ↥D → Bool) :
    boltzmann ((graph D).edges (inside D S))
      (edgeExponents (graph D).left (graph D).right) (graph D).coupling σ =
    boltzmann ((graph S).edges Finset.univ)
      (edgeExponents (graph S).left (graph S).right) (graph S).coupling (σ ∘ inclusion h) := by
  simp only [boltzmann, edgeExponents, monomial_add, RandomCurrent.monomial_single, coupling_eq]
  congr 1
  symm
  refine Finset.sum_bij (fun e _ => bondInclusion h e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e _
    exact mem_edges_inside.mpr e.property
  · exact fun _ _ _ _ he => (bondInclusion h).injective he
  · intro e he
    exact ⟨⟨e.val, mem_edges_inside.mp he⟩, by simp, rfl⟩

/-- Restriction of the ambient graph to S gives exactly the two-source
partition function on S. The extra spin multiplicity cancels the extra
factor of two per vertex in the current expansion. -/
theorem Z_inside_pair (h : S ⊆ D) (P Q : Finset ↥S) :
    (graph D).Z (inside D S) (src (P.map (inclusion h)) + src (Q.map (inclusion h))) =
      (graph S).Z Finset.univ (src P + src Q) := by
  obtain ⟨c, _, hsum⟩ := sum_pullbackSpinConfig (inclusion h)
  have hc : (2 : ℝ) ^ Fintype.card ↥D = c * (2 : ℝ) ^ Fintype.card ↥S := by
    simpa [Fintype.card_fun] using hsum (fun _ => 1)
  apply mul_left_cancel₀ (show (2 : ℝ) ^ Fintype.card ↥D ≠ 0 by positivity)
  rw [← spin_sum_pair, hc, mul_assoc, ← spin_sum_pair, ← hsum]
  simp only [boltzmann_inside h, Finset.prod_map, Function.comp_apply]

/-- The normalized multipoint function on S is bounded by the one on the
larger graph D with the same labels. -/
theorem sourceRatio_le_of_subset (h : S ⊆ D) (P Q : Finset ↥S) :
    (graph S).Z Finset.univ (src P + src Q) / Grid.Z S ≤
      (graph D).Z Finset.univ (src (P.map (inclusion h)) + src (Q.map (inclusion h))) /
        Grid.Z D := by
  rw [← Z_inside_pair h, ← Z_inside h]
  exact (graph D).sourceRatio_mono (Finset.subset_univ _) _

end IsingI.Wire
end
