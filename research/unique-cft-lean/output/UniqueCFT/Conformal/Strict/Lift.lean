module

public import UniqueCFT.Conformal.FiniteChain.Extension
public import UniqueCFT.Analysis.Modular.Core

/-! Two standard corners in a common ambient Hilbert space. No inclusion
of the support subspaces is assumed. A compressed graph pair can be
approximated in the original representation. Equality of the polar
vectors then transfers the associated mixed coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Corner

open UniqueCFT.Modular Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω : H} (a : Corner M Ω) (b : Corner N Ω)

/-- Every graph pair on the support is a strong-star limit at the
original vector. -/
theorem graph_lift {u v : a.K} (hg : Graph (standard a.cyclic a.dual) u v)
    {D : Set (H × H)} (hd : IsClosed D)
    (h : ∀ X ∈ M, (X Ω, star X Ω) ∈ D) : (u.val, v.val) ∈ D := by
  have hc : IsClosed {p : a.K × a.K | (p.1.val,p.2.val) ∈ D} :=
    hd.preimage (by fun_prop)
  obtain ⟨X,hX,h₁,h₂⟩ := graph_approx a.cyclic a.dual hg
  change (u,v) ∈ {p : a.K × a.K | (p.1.val,p.2.val) ∈ D}
  refine hc.mem_of_tendsto (h₁.prodMk_nhds h₂) (Eventually.of_forall fun n => ?_)
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨A,hA,ha⟩ := a.approx_family (hX n) (fun _ : Unit => a.point) he
  obtain ⟨Z,hZ,hz⟩ := a.restrict_action hA
  refine ⟨(a.compress A a.point,star (a.compress A) a.point), ?_, ?_⟩
  · change ((a.compress A a.point).val,(star (a.compress A) a.point).val) ∈ D
    rw [← (hz a.point).1, ← (hz a.point).2]
    exact h Z hZ
  · rw [dist_comm, Prod.dist_eq]
    exact max_lt (ha ()).1 (ha ()).2

private abbrev J := modularConjugation (standard a.cyclic a.dual)

private theorem polar_inner {A : a.K →L[ℂ] a.K} (ha : A ∈ a.algebra) (x : a.K)
    {Z : H →L[ℂ] H} (hz : Z ∈ M) :
    ⟪a.J.act x, a.J.push A (a.compress Z a.point)⟫_ℂ =
      ⟪(a.J.act x).val, Z (a.J.act (A a.point)).val⟫_ℂ := by
  have hh := a.J.push_mem_image ha
  rw [show a.J.image a.algebra = _ from conjugation_image a.cyclic a.dual] at hh
  rw [← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp hh _ (a.mem hz),
    mul_apply_eq_comp, Conjugation.push_apply, show a.J.act a.point = a.point from
      modularConjugation_vacuum a.cyclic a.dual, a.inner_compress]

/-- A common polar vector sees the same coefficient of any pair of
observables whose conjugates agree on the vacuum. -/
theorem coefficient_eq (h : M ≤ N) {x : a.K} {y : b.K}
    (hxy : (polar (standard a.cyclic a.dual) x).val =
      (polar (standard b.cyclic b.dual) y).val)
    {A : a.K →L[ℂ] a.K} {B : b.K →L[ℂ] b.K} (ha : A ∈ a.algebra) (hb : B ∈ b.algebra)
    (he : (polar (standard a.cyclic a.dual) (A a.point)).val =
      (polar (standard b.cyclic b.dual) (B b.point)).val) :
    ⟪x, A x⟫_ℂ = ⟪y, B y⟫_ℂ := by
  change (a.J.act x).val = (b.J.act y).val at hxy
  change (a.J.act (A a.point)).val = (b.J.act (B b.point)).val at he
  let P := b.K.toSubmodule.orthogonalProjectionOnto
  let D := {z : a.K | ⟪a.J.act x, a.J.push A z⟫_ℂ =
    ⟪b.J.act y, b.J.push B (P z.val)⟫_ℂ}
  have hd : IsClosed D := isClosed_eq (by fun_prop) (by fun_prop)
  have heq : a.J.act x ∈ D := by
    apply closure_minimal _ hd (a.cyclic (a.J.act x))
    rintro _ ⟨X,rfl⟩
    let D' := {z : Unit → a.K | z () ∈ D}
    have hd' : IsClosed D' := hd.preimage (continuous_apply ())
    apply a.transfer (fun _ : Unit => a.point) hd' _ X.property
    intro C hc
    obtain ⟨Z,hz,hr⟩ := a.restrict_action hc
    change ⟪a.J.act x, a.J.push A (a.compress C a.point)⟫_ℂ =
      ⟪b.J.act y, b.J.push B (P (a.compress C a.point).val)⟫_ℂ
    have hp : a.compress Z a.point = a.compress C a.point := by
      change a.K.toSubmodule.orthogonalProjectionOnto (Z a.point.val) = _
      rw [(hr a.point).1, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [← (hr a.point).1, ← hp]
    change ⟪a.J.act x, a.J.push A (a.compress Z a.point)⟫_ℂ =
      ⟪b.J.act y, b.J.push B (b.compress Z b.point)⟫_ℂ
    rw [a.polar_inner ha x hz, b.polar_inner hb y (h hz), hxy, he]
  change ⟪a.J.act x, a.J.push A (a.J.act x)⟫_ℂ =
    ⟪b.J.act y, b.J.push B (P (a.J.act x).val)⟫_ℂ at heq
  have hp : P (a.J.act x).val = b.J.act y := by
    rw [hxy]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
  rw [hp, Conjugation.push_apply, Conjugation.push_apply, Conjugation.twice,
    Conjugation.twice, Conjugation.inner_eq, Conjugation.inner_eq] at heq
  rw [← inner_conj_symm, ← inner_conj_symm y, heq]

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Corner
end
