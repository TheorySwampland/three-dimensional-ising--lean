module

public import NonzeroQFT.InsertionAnalytic
public import NonzeroQFT.InsertionAnalyticConservation
public import NonzeroQFT.InsertionAnalyticOperator
public import NonzeroQFT.InsertionAnalyticPairing

/-!
# Self-adjoint closure on a total family of analytic insertion vectors

For each vector in a total family it suffices to have all iterates of the
symmetric operator and absolute convergence of their exponential series.
The norm along the imaginary axis eliminates both deficiency spaces.
-/

public section
noncomputable section

open Set
open scoped ComplexConjugate

namespace NonzeroQFT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric partial operator has self-adjoint closure if a total family has
entire iterates. Only the linear span of the initial vectors must be dense. -/
theorem insertion_isSelfAdjoint_closure_of_entire_iterates {A : H →ₗ.[ℂ] H}
    (hsym : A.IsFormalAdjoint A) {S : Set H} (hS : Dense (Submodule.span ℂ S : Set H))
    (horbit : ∀ x ∈ S, ∃ v : ℕ → A.domain, (v 0 : H) = x ∧
      (∀ n, A (v n) = (v (n + 1) : H)) ∧
      ∀ (m : ℕ) (z : ℂ), Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • (v (n + m) : H)‖)) :
    IsSelfAdjoint A.closure := by
  have hdom : Dense (A.domain : Set H) := hS.mono <| Submodule.span_le.mpr (by
    intro x hx
    obtain ⟨v, rfl, _⟩ := horbit x hx
    exact (v 0).property)
  have hdef (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) (y : A.adjoint.domain)
      (hy : A.adjoint y = c • (y : H)) : (y : H) = 0 := by
    have hpair : S ⊆ LinearMap.ker ((innerSL ℂ (y : H)).toLinearMap) := by
      intro x hx
      obtain ⟨v, rfl, hv, hs⟩ := horbit x hx
      let u (n : ℕ) : H := v n
      have hsymm (i j : ℕ) : inner ℂ (u (i + 1)) (u j) = inner ℂ (u i) (u (j + 1)) := by
        dsimp [u]
        rw [← hv, ← hv]
        exact hsym (v i) (v j)
      have hrec (n : ℕ) : inner ℂ (y : H) (u (n + 1)) = conj c * inner ℂ (y : H) (u n) := by
        dsimp [u]
        rw [← hv, ← LinearPMap.adjoint_isFormalAdjoint hdom y (v n), hy, inner_smul_left]
      have hconj : conj c = Complex.I ∨ conj c = -Complex.I := by
        rcases hc with rfl | rfl <;> simp
      exact insertionAnalytic_inner_eq_zero u (y : H) _ hconj hrec
        (by simpa only [Nat.add_zero] using hs 0) (insertionAnalyticVector_norm_imag u hsymm hs)
    have hker := Submodule.span_le.mpr hpair
    exact hS.eq_of_inner_left ℂ fun x hx => by
      simpa only [inner_zero_left] using (show inner ℂ (y : H) x = 0 from hker hx)
  exact insertion_isSelfAdjoint_closure_of_noDeficiency hdom hsym
    (hdef Complex.I (.inl rfl)) (hdef (-Complex.I) (.inr rfl))

/-- The logarithmic moment estimate (A34) on a total family of actual insertion
orbits implies that the symmetric insertion has a self-adjoint closure. The
constants and polynomial degree may depend on the starting vector. -/
theorem insertion_isSelfAdjoint_closure_of_moment_bound {A : H →ₗ.[ℂ] H}
    (hsym : A.IsFormalAdjoint A) {S : Set H} (hS : Dense (Submodule.span ℂ S : Set H))
    (horbit : ∀ x ∈ S, ∃ v : ℕ → A.domain, (v 0 : H) = x ∧
      (∀ n, A (v n) = (v (n + 1) : H)) ∧ ∃ (D B : ℝ) (k : ℕ), 0 ≤ B ∧
        ∀ n : ℕ, ‖(v n : H)‖ ^ 2 ≤
          D * (1 + (n : ℝ)) ^ (2 * k) * (B * Real.log (Real.exp 1 + n)) ^ n) :
    IsSelfAdjoint A.closure := by
  apply insertion_isSelfAdjoint_closure_of_entire_iterates hsym hS
  intro x hx
  obtain ⟨v, hv₀, hv, D, B, k, hB, h⟩ := horbit x hx
  exact ⟨v, hv₀, hv, insertionAnalytic_shifted_norm (fun n => (v n : H)) hB h⟩

/-- Once the closure is self-adjoint, every self-adjoint extension coincides with it. -/
theorem insertion_selfAdjoint_extension_unique {A T : H →ₗ.[ℂ] H}
    (hclosure : IsSelfAdjoint A.closure) (hT : IsSelfAdjoint T) (hext : A ≤ T) :
    T = A.closure := by
  have hc := hT.isClosed.isClosable.leIsClosable hext
  have hle : A.closure ≤ T := by
    apply LinearPMap.le_of_le_graph
    rw [← hc.graph_closure_eq_closure_graph]
    exact A.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le hext) hT.isClosed
  have hsym : A.closure.IsFormalAdjoint T := by
    intro x y
    rw [A.closure.apply_comp_inclusion hle x]
    have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hT] at h
    exact h (Submodule.inclusion hle.1 x) y
  have hreverse := hsym.le_adjoint hclosure.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hclosure] at hreverse
  exact le_antisymm hreverse hle

end NonzeroQFT
