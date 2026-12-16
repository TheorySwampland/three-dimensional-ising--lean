module

public import IsingI.Harnack.Graph

/-!
# Two positive magnetic probes

The edge set retains all original labels. A new edge joins each ordinary
vertex to each of two free spins, including zero-strength edges.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent

variable {V E : Type}

def ghost (g : Graph V E) (h k : V → ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    Graph (V ⊕ Bool) (E ⊕ V × Bool) where
  left := Sum.elim (fun e => .inl (g.left e)) (fun p => .inl p.1)
  right := Sum.elim (fun e => .inl (g.right e)) (fun p => .inr p.2)
  coupling := Sum.elim g.coupling (fun p => if p.2 then k p.1 else h p.1)
  nonneg := by
    rintro (e | ⟨i, b⟩)
    · exact g.nonneg e
    · cases b
      · exact hh i
      · exact hk i

def lifted (D : Finset V) : Finset (V ⊕ Bool) := D.disjSum Finset.univ

@[simp] theorem inl_mem_lifted (D : Finset V) (x : V) : Sum.inl x ∈ lifted D ↔ x ∈ D := by
  simp [lifted]

@[simp] theorem inr_mem_lifted (D : Finset V) (b : Bool) : Sum.inr b ∈ lifted D := by
  simp [lifted]

@[simp] theorem lifted_univ [Fintype V] :
    lifted (Finset.univ : Finset V) = Finset.univ := by
  ext (x | b) <;> simp

end UniqueCFT.Fusion

end
