module

public import StressTensor.IsingIII.RealTime.Schur.Vacuum

/-! # Recovering intersection matrix elements from a cyclic commutant -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur.SymmetricGraph
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : E →ₗ.[ℂ] E} {x y u v Ω : E} {c : ℂ}

/-- A formal-adjoint identity evaluated on two graph pairs. -/
theorem graph_pairing (h : A.IsFormalAdjoint B)
    (hp : (x,y) ∈ A.graph) (hq : (u,v) ∈ B.graph) : ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ := by
  obtain ⟨s, hs, hs'⟩ := A.mem_graph_iff.mp hp
  obtain ⟨t, ht, ht'⟩ := B.mem_graph_iff.mp hq
  change s.val = x at hs
  change t.val = u at ht
  change A s = y at hs'
  change B t = v at ht'
  rw [← hs, ← ht, ← hs', ← ht']
  exact h s t

/-- Equality on a dense orbit, tested with the formal adjoints, gives
the conjugate coefficient on the intersection of the domains. -/
theorem conjugate_on_intersection {A' B' : E →ₗ.[ℂ] E}
    (ha : A'.IsFormalAdjoint A) (hb : B'.IsFormalAdjoint B)
    {D : Set E} (hd : Dense D)
    (ho : ∀ z ∈ D, ∃ w, (z, c • w) ∈ A'.graph ∧ (z,w) ∈ B'.graph)
    (hx : (x,y) ∈ A.graph) (hu : (x,u) ∈ B.graph) :
    y = conj c • u := by
  apply ext_inner_left ℂ
  refine hd.induction (P := fun z => ⟪z,y⟫_ℂ = ⟪z,conj c • u⟫_ℂ) ?_
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
  intro z hz
  obtain ⟨w, hw, hv⟩ := ho z hz
  rw [← graph_pairing ha hw hx, inner_smul_left, graph_pairing hb hv hu, inner_smul_right]

variable [CompleteSpace E] {M : VonNeumannAlgebra E}

/-- The graph of an affiliated operator is invariant under the action
of the commutant on both coordinates. -/
theorem affiliated_pair (ha : Affiliated (graph A) M) {Y : E →L[ℂ] E}
    (hy : Y ∈ M.commutant) (hp : (x,y) ∈ A.graph) : (Y x, Y y) ∈ A.graph :=
  ha Y hy (Double.pair x y) hp

/-- This step uses only symmetry and commutant cyclicity. It does not
identify closed extensions. -/
theorem affiliated_intersection
    (ha : A.IsFormalAdjoint A) (hb : B.IsFormalAdjoint B)
    (la : Affiliated (graph A) M) (lb : Affiliated (graph B) M)
    (hd : Dense {z : E | ∃ Y : E →L[ℂ] E, Y ∈ M.commutant ∧ z = Y Ω})
    (hΩ : (Ω, c • v) ∈ A.graph) (hΩ' : (Ω,v) ∈ B.graph)
    (hx : (x,y) ∈ A.graph) (hu : (x,u) ∈ B.graph) :
    y = conj c • u := by
  apply conjugate_on_intersection ha hb hd _ hx hu
  rintro _ ⟨Y, hY, rfl⟩
  refine ⟨Y v, ?_, affiliated_pair lb hY hΩ'⟩
  rw [← map_smul]
  exact affiliated_pair la hY hΩ

theorem real_of_affiliated
    (ha : A.IsFormalAdjoint A) (hb : B.IsFormalAdjoint B)
    (la : Affiliated (graph A) M) (lb : Affiliated (graph B) M)
    (hd : Dense {z : E | ∃ Y : E →L[ℂ] E, Y ∈ M.commutant ∧ z = Y Ω})
    (hΩ : (Ω, c • v) ∈ A.graph) (hΩ' : (Ω,v) ∈ B.graph) (hv : v ≠ 0) :
    (c.re : ℂ) = c := by
  apply Complex.conj_eq_iff_re.mp
  exact smul_left_injective ℂ hv
    (affiliated_intersection ha hb la lb hd hΩ hΩ' hΩ hΩ').symm

end StressTensor.IsingIII.FieldIdentity
