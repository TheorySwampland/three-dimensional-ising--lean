module

public import NonzeroQFT.InsertionAnalyticClosure
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Null-space descent and self-adjoint closure of the shift on the limiting
vectors in the rotation audit §7.1. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Filter Set
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def orbitGraph (v : ι → ℕ → H) : Submodule ℂ (H × H) :=
  Submodule.span ℂ (range fun p : ι × ℕ => (v p.1 p.2, v p.1 (p.2+1)))

private theorem orbitGraph_mem (v : ι → ℕ → H) (i : ι) (n : ℕ) :
    (v i n, v i (n+1)) ∈ orbitGraph v := Submodule.subset_span ⟨(i,n), rfl⟩

private theorem orbitGraph_symmetric (v : ι → ℕ → H)
    (hsym : ∀ i j n m, inner ℂ (v i (n+1)) (v j m) = inner ℂ (v i n) (v j (m+1)))
    {p q : H × H} (hp : p ∈ orbitGraph v) (hq : q ∈ orbitGraph v) :
    inner ℂ p.2 q.1 = inner ℂ p.1 q.2 := by
  have hsingle (i : ι) (n : ℕ) : inner ℂ (v i (n+1)) q.1 = inner ℂ (v i n) q.2 := by
    induction hq using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨⟨j,m⟩, rfl⟩ := ha
      exact hsym i j n m
    | zero => simp
    | add a b _ _ ha hb => simp [inner_add_right, ha, hb]
    | smul c a _ ha => simp [inner_smul_right, ha]
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨i,n⟩, rfl⟩ := ha
    exact hsingle i n
  | zero => simp
  | add a b _ _ ha hb => simp [inner_add_left, ha, hb]
  | smul c a _ ha => simp [inner_smul_left, ha]

variable [CompleteSpace H]

/-- A dense set of initial vectors, the mixed Gram shift identity and logarithmic
moment growth determine a self-adjoint operator on the Hilbert space itself.
On each prescribed orbit this operator maps the nth vector to the next one. -/
theorem exists_selfAdjoint_insertion_of_entire_orbits (v : ι → ℕ → H)
    (hdense : Dense (Submodule.span ℂ (range fun i => v i 0) : Set H))
    (hsym : ∀ i j n m, inner ℂ (v i (n+1)) (v j m) = inner ℂ (v i n) (v j (m+1)))
    (hgrowth : ∀ i m (z : ℂ), Summable (fun n : ℕ =>
      ‖(z ^ n / (n.factorial : ℂ)) • v i (n + m)‖)) :
    ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧
      ∀ i n, (v i n, v i (n+1)) ∈ A.graph := by
  let G := orbitGraph v
  have hzero (p : H × H) (hp : p ∈ G) (h : p.1 = 0) : p.2 = 0 := by
    have hker : range (fun i => v i 0) ⊆ LinearMap.ker ((innerSL ℂ p.2).toLinearMap) := by
      rintro _ ⟨i,rfl⟩
      exact (orbitGraph_symmetric v hsym hp (orbitGraph_mem v i 0)).trans
        (by simp [h])
    have hspan := Submodule.span_le.mpr hker
    exact hdense.eq_of_inner_left ℂ fun x hx => by
      simpa only [inner_zero_left] using (show inner ℂ p.2 x = 0 from hspan hx)
  let T := G.toLinearPMap
  have hG : T.graph = G := G.toLinearPMap_graph_eq hzero
  have hT : T.IsFormalAdjoint T := by
    intro x y
    have hx := T.mem_graph x
    have hy := T.mem_graph y
    rw [hG] at hx hy
    exact orbitGraph_symmetric v hsym hx hy
  have hv (i : ι) (n : ℕ) : (v i n, v i (n+1)) ∈ T.graph := hG ▸ orbitGraph_mem v i n
  have hself := insertion_isSelfAdjoint_closure_of_entire_iterates hT hdense (by
    rintro _ ⟨i,rfl⟩
    choose u hu hu' using fun n => T.mem_graph_iff.mp (hv i n)
    refine ⟨u, hu 0, fun n => (hu' n).trans (hu (n+1)).symm, ?_⟩
    simpa only [hu] using hgrowth i)
  exact ⟨T.closure, hself, fun i n => LinearPMap.le_graph_of_le T.le_closure (hv i n)⟩

/-- An (A34) estimate for the generating orbits supplies the entire-vector
summability needed by the graph construction. -/
theorem exists_selfAdjoint_insertion_of_orbits (v : ι → ℕ → H)
    (hdense : Dense (Submodule.span ℂ (range fun i => v i 0) : Set H))
    (hsym : ∀ i j n m, inner ℂ (v i (n+1)) (v j m) = inner ℂ (v i n) (v j (m+1)))
    (hgrowth : ∀ i, ∃ (D B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ n,
      ‖v i n‖^2 ≤ D * (1 + (n : ℝ))^(2*k) * (B * Real.log (Real.exp 1 + n))^n) :
    ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧
      ∀ i n, (v i n, v i (n+1)) ∈ A.graph := by
  apply exists_selfAdjoint_insertion_of_entire_orbits v hdense hsym
  intro i
  obtain ⟨D,B,k,hB,h⟩ := hgrowth i
  exact insertionAnalytic_shifted_norm (v i) hB h

/-- Power limits of symmetric smeared insertions retain both their mixed Gram
identity and their uniform moment estimate. These limits realize the self-adjoint
point insertion whenever the zero-power vectors have dense span. -/
theorem exists_selfAdjoint_insertion_of_powerLimits {α : Type*} {l : Filter α} [l.NeBot]
    (u : α → ι → ℕ → H) (v : ι → ℕ → H)
    (hlim : ∀ i n, Tendsto (fun e => u e i n) l (𝓝 (v i n)))
    (hdense : Dense (Submodule.span ℂ (range fun i => v i 0) : Set H))
    (hsym : ∀ i j n m, ∀ᶠ e in l,
      inner ℂ (u e i (n+1)) (u e j m) = inner ℂ (u e i n) (u e j (m+1)))
    (hgrowth : ∀ i, ∃ (D B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ n, ∀ᶠ e in l,
      ‖u e i n‖^2 ≤ D * (1 + (n : ℝ))^(2*k) * (B * Real.log (Real.exp 1 + n))^n) :
    ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧
      ∀ i n, (v i n, v i (n+1)) ∈ A.graph := by
  apply exists_selfAdjoint_insertion_of_orbits v hdense
  · intro i j n m
    exact tendsto_nhds_unique_of_eventuallyEq ((hlim i (n+1)).inner (hlim j m))
      ((hlim i n).inner (hlim j (m+1))) (hsym i j n m)
  · intro i
    obtain ⟨D,B,k,hB,h⟩ := hgrowth i
    exact ⟨D,B,k,hB, fun n => le_of_tendsto ((hlim i n).norm.pow 2) (h n)⟩

end NonzeroQFT
end
