module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms

/-! Compatibility of arbitrarily many linear equations in formal
coefficients. The output spaces of the equations may differ and need
not be finite dimensional. Each equation sees finitely many inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open LinearMap Module

variable {k I J U W : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W]

/-- A finitely consistent prescription on vectors extends to a
linear map. Every relation among the vectors has finite support. -/
theorem extend_table (a : J → U) (b : J → W)
    (hf : ∀ s : Finset J, ∃ f : U →ₗ[k] W, ∀ j ∈ s, f (a j) = b j) :
    ∃ f : U →ₗ[k] W, ∀ j, f (a j) = b j := by
  let A := Finsupp.linearCombination k a
  let B := Finsupp.linearCombination k b
  have hk : ker A ≤ ker B := by
    intro v hv
    obtain ⟨f,hf⟩ := hf v.support
    have he : B v = f (A v) := by
      simp only [A,B,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
      exact Finset.sum_congr rfl fun i hi => by rw [hf i hi]
    rw [mem_ker,he,show A v = 0 from hv,map_zero]
  let g := ((ker A).liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨f,hg⟩ := g.exists_extend
  have he (v) : f (A v) = B v := by
    have h := DFunLike.congr_fun hg (A.quotKerEquivRange ((ker A).mkQ v))
    change f (A v) = (ker A).liftQ B hk
      (A.quotKerEquivRange.symm (A.quotKerEquivRange ((ker A).mkQ v))) at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  refine ⟨f,fun j => ?_⟩
  simpa only [A,B,Finsupp.linearCombination_single,one_smul] using he (Finsupp.single j 1)

/-- The scalar row form of linear compactness. -/
theorem compact_finsupp (a : J → I →₀ k) (b : J → k)
    (hf : ∀ s : Finset J, ∃ x : I → k, ∀ j ∈ s, Finsupp.linearCombination k x (a j) = b j) :
    ∃ x : I → k, ∀ j, Finsupp.linearCombination k x (a j) = b j := by
  obtain ⟨f,hf⟩ := extend_table (k := k) a b (fun s => by
    obtain ⟨x,hx⟩ := hf s
    exact ⟨Finsupp.linearCombination k x,hx⟩)
  let x (i : I) := f (Finsupp.single i 1)
  have he : Finsupp.linearCombination k x = f := by
    ext i
    change Finsupp.linearCombination k x (Finsupp.single i 1) = f (Finsupp.single i 1)
    rw [Finsupp.linearCombination_single,one_smul]
  exact ⟨x,fun j => by rw [he,hf]⟩

private theorem bidual_row (F : Dual k (Dual k (I → k))) (q : Dual k (I → k))
    (s : Finset I) (h : ∀ x : I → k, (∀ i ∈ s, x i = 0) → q x = 0) :
    F q = q (fun i => F (LinearMap.proj i)) := by
  let e (i : s) : Dual k (I → k) := LinearMap.proj i.val
  let x (i : I) := F (LinearMap.proj i)
  have hi : ⨅ i, ker (e i) ≤ ker q := by
    intro y hy
    exact h y fun i hi => (Submodule.mem_iInf _).mp hy ⟨i,hi⟩
  have he : Submodule.span k (Set.range e) ≤ ker (F - Dual.eval k (I → k) x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr rfl
  exact sub_eq_zero.mp (he (mem_span_of_iInf_ker_le_ker hi))

variable {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]

theorem linear_compact (L : ∀ j, (I → k) →ₗ[k] V j) (b : ∀ j, V j)
    (hs : ∀ j, ∃ s : Finset I, ∀ x : I → k, (∀ i ∈ s, x i = 0) → L j x = 0)
    (hf : ∀ s : Finset J, ∃ x : I → k, ∀ j ∈ s, L j x = b j) :
    ∃ x : I → k, ∀ j, L j x = b j := by
  classical
  let T := Σ j, Dual k (V j)
  let a (t : T) : Dual k (I → k) := t.2.comp (L t.1)
  let c (t : T) := t.2 (b t.1)
  have h (s : Finset T) : ∃ F : Dual k (Dual k (I → k)), ∀ t ∈ s, F (a t) = c t := by
    obtain ⟨x,hx⟩ := hf (s.image Sigma.fst)
    refine ⟨Dual.eval k (I → k) x,fun t ht => ?_⟩
    change t.2 (L t.1 x) = t.2 (b t.1)
    rw [hx t.1 (Finset.mem_image_of_mem _ ht)]
  obtain ⟨F,hF⟩ := extend_table (k := k) a c h
  refine ⟨fun i => F (LinearMap.proj i),fun j => sub_eq_zero.mp ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  obtain ⟨s,hs⟩ := hs j
  have he := bidual_row F (φ.comp (L j)) s (fun x hx => by
    rw [comp_apply,hs x hx,map_zero])
  rw [map_sub]
  exact sub_eq_zero.mpr (he.symm.trans (hF ⟨j,φ⟩))

theorem compact (L : ∀ j, (I → k) →ₗ[k] V j) (b : ∀ j, V j)
    (hs : ∀ j, ∃ s : Finset I, ∀ x y : I → k, (∀ i ∈ s, x i = y i) → L j x = L j y)
    (hf : ∀ s : Finset J, ∃ x : I → k, ∀ j ∈ s, L j x = b j) :
    ∃ x : I → k, ∀ j, L j x = b j := by
  refine linear_compact L b (fun j => ?_) hf
  obtain ⟨s,h⟩ := hs j
  exact ⟨s,fun x hx => (h x 0 hx).trans (map_zero _)⟩

end UniqueCFT.Rigidity.Arc
end
