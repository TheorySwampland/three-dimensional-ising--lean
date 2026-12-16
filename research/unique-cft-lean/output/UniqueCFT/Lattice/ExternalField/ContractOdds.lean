module

public import UniqueCFT.Lattice.ExternalField.ContractLaw
public import UniqueCFT.Lattice.ExternalField.Separated
public import UniqueCFT.Lattice.Mirror.Cover.Surface

/-!
# Odds on a contracted terminal

The wired law restricts the near block to its two constant patterns.
The isolated-spin multiplicity is the same for every entry and hence
cancels out of the cross ratios.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

variable {V E : Type} [DecidableEq V]

/-- Read the ordinary spins of an observed block in the enlarged space. -/
def readSome (T : Finset V) (v : ↥(T.image Option.some) → Bool) (i : ↥T) : Bool :=
  v ⟨some i.val, Finset.mem_image_of_mem _ i.property⟩

private theorem restrict_some {S T : Finset V} (hST : Disjoint S T)
    (τ : Option V → Bool) (v : ↥(T.image Option.some) → Bool) :
    (fun i : ↥(T.image Option.some) => τ i.val) = v ↔
    (fun i : ↥T => τ (contractVertex S i.val)) = readSome T v := by
  have hs (i : ↥T) : contractVertex S i.val = some i.val :=
    ite_eq_right (Finset.disjoint_right.mp hST i.property)
  simp only [hs]
  constructor
  · intro h
    exact funext fun i => congrFun h ⟨some i.val, Finset.mem_image_of_mem _ i.property⟩
  · intro h
    funext i
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp i.property
    have hi : i = ⟨some j, Finset.mem_image_of_mem Option.some hj⟩ := Subtype.ext he.symm
    rw [hi]
    exact congrFun h ⟨j, hj⟩

omit [DecidableEq V] in
private theorem restrict_none (τ : Option V → Bool)
    (u : ↥({none} : Finset (Option V)) → Bool) :
    (fun i : ↥({none} : Finset (Option V)) => τ i.val) = u ↔
      τ none = u ⟨none, Finset.mem_singleton_self _⟩ := by
  constructor
  · exact fun h => congrFun h ⟨none, Finset.mem_singleton_self _⟩
  · intro h
    funext i
    have he : i = ⟨none, Finset.mem_singleton_self _⟩ :=
      Subtype.ext (Finset.mem_singleton.mp i.property)
    rw [he]
    exact h

variable [Fintype V] [Fintype E] (G : RandomCurrent.Graph V E) (g : V → ℝ)
    (S T : Finset V)

theorem blockWeight_contract (hST : Disjoint S T)
    (u : ↥({none} : Finset (Option V)) → Bool) (v : ↥(T.image Option.some) → Bool) :
    blockWeight (coupling (contractGraph G S)) (contractField S g) {none} (T.image Option.some) u v =
      (Fintype.card (↥S → Bool) : ℝ) *
        blockWeight (coupling G) g S T (fun _ => u ⟨none, Finset.mem_singleton_self _⟩) (readSome T v) := by
  rw [← projected_numerator_contract]
  unfold blockWeight
  apply Finset.sum_congr (by ext; simp)
  intro τ _
  simp only [restrict_none, restrict_some hST, Erasure.pinMass]
  by_cases h : (fun i : ↥T => τ (contractVertex S i.val)) = readSome T v <;> simp [h]

theorem crossRatioBound_contract (hST : Disjoint S T) {C : ℝ}
    (h : CrossRatioBound (blockWeight (coupling G) g S T) C) :
    CrossRatioBound
      (blockWeight (coupling (contractGraph G S)) (contractField S g) {none} (T.image Option.some)) C := by
  intro u u' v v'
  simp only [blockWeight_contract G g S T hST]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Fintype.card (↥S → Bool) : ℝ) _
    (Fintype.card (↥S → Bool) : ℝ), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _ _ _ _) (mul_self_nonneg _)

/-- Uniform comparison for an inner wired surface against every set
of observations beyond a positive relative separation. -/
theorem exists_terminal_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
    ∀ (D : Finset Site) (o : Site) (r d : ℕ), b ≤ d → r ≤ k * d →
    ∀ U : Finset ↥D, (∀ x ∈ U, r + d ≤ latticeRadius (x.val - o)) → ∀ f : ↥D → ℝ,
    CrossRatioBound
      (blockWeight (coupling (contractGraph (graph D) (surface D o r)))
        (contractField (surface D o r) f) {none} (U.image Option.some)) C := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro D o r d hd hr U hU f
  apply crossRatioBound_contract
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have ht := hU i hj
    rw [mem_surface.mp hi] at ht
    omega
  · refine h D o d hd _ _ (fun _ hi => (mem_surface.mp hi).trans_le hr) ?_ f
    intro i hi j hj
    have ht := radius_triangle j.val i.val o
    rw [mem_surface.mp hi] at ht
    have := hU j hj
    omega

end UniqueCFT.Mixing
end
