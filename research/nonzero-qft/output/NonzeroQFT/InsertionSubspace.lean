module

public import NonzeroQFT.InsertionGraph
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! A self-adjoint insertion on the span of the point orbits may be extended by
zero on its orthogonal complement in the full OS space. This suffices to apply
bounded spectral truncations to actual vectors. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Set
open scoped InnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Given symmetric orbits satisfying (A34), one self-adjoint operator realizes
all of them on the ambient Hilbert space. On the orthogonal complement of the
closed span of all the orbit vectors the chosen operator vanishes. -/
theorem exists_selfAdjoint_insertion_on_orbit_span (v : ι → ℕ → H)
    (hsym : ∀ i j n m, inner ℂ (v i (n+1)) (v j m) = inner ℂ (v i n) (v j (m+1)))
    (hgrowth : ∀ i, ∃ (D B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ n,
      ‖v i n‖^2 ≤ D * (1 + (n : ℝ))^(2*k) * (B * Real.log (Real.exp 1 + n))^n) :
    ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧ (∀ i n, (v i n, v i (n+1)) ∈ A.graph) ∧
      ∀ x, (∀ i n, inner ℂ (v i n) x = 0) → (x,0) ∈ A.graph := by
  classical
  let S := Submodule.span ℂ (range (fun a : ι × ℕ => v a.1 a.2))
  let C := S.topologicalClosure
  let : CompleteSpace C := S.isClosed_topologicalClosure.completeSpace_coe
  let w : (ι × ℕ) ⊕ Cᗮ → ℕ → H := Sum.elim (fun a m => v a.1 (a.2 + m))
    (fun y m => if m = 0 then y.val else 0)
  let T := Submodule.span ℂ (range (fun i => w i 0))
  have hmem (i n) : v i n ∈ C := S.le_topologicalClosure (Submodule.subset_span ⟨(i,n), rfl⟩)
  have hdense : Dense (T : Set H) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    apply top_unique
    rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := C)]
    refine sup_le (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)) ?_
    · rintro x ⟨⟨i,n⟩,rfl⟩
      exact Submodule.subset_span ⟨Sum.inl (i,n), by simp [w]⟩
    · intro x hx
      exact T.le_topologicalClosure (Submodule.subset_span ⟨Sum.inr (⟨x,hx⟩ : Cᗮ), by simp [w]⟩)
  have hw (i j) (n m : ℕ) :
      inner ℂ (w i (n+1)) (w j m) = inner ℂ (w i n) (w j (m+1)) := by
    rcases i with ⟨i,l⟩ | i <;> rcases j with ⟨j,p⟩ | j
    · simpa [w, Nat.add_assoc] using hsym i j (l+n) (p+m)
    · by_cases hm : m = 0 <;> simp [w, hm, C.inner_right_of_mem_orthogonal (hmem i _) j.property]
    · by_cases hn : n = 0 <;> simp [w, hn, C.inner_left_of_mem_orthogonal (hmem j _) i.property]
    · simp [w]
  obtain ⟨A,hA,hact⟩ := exists_selfAdjoint_insertion_of_entire_orbits w hdense hw (by
    intro a m z
    rcases a with ⟨i,k⟩ | x
    · obtain ⟨D,B,d,hB,h⟩ := hgrowth i
      simpa [w, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        insertionAnalytic_shifted_norm (v i) hB h (k+m) z
    · apply summable_of_ne_finset_zero (s := {0})
      intro n hn
      have h : n ≠ 0 := by simpa using hn
      simp [w, h])
  refine ⟨A,hA,fun i n => ?_, fun x hx => ?_⟩
  · simpa [w] using hact (Sum.inl (i,0)) n
  · have horth : x ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal']
      have hker : S ≤ LinearMap.ker (innerSL ℂ x).toLinearMap := Submodule.span_le.mpr (by
        rintro _ ⟨⟨i,n⟩,rfl⟩
        change inner ℂ x (v i n) = 0
        rw [← inner_conj_symm, hx]
        simp)
      exact fun y hy => hker hy
    have horth' : x ∈ Cᗮ := by simpa [C] using horth
    simpa [w] using hact (Sum.inr (⟨x,horth'⟩ : Cᗮ)) 0

end NonzeroQFT
end
