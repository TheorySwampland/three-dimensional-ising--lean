module

public import UniqueCFT.Conformal.FiniteChain.Center
public import UniqueCFT.Conformal.FiniteChain.Support
public import UniqueCFT.Entropy.FiniteChain.Transport

/-! Identities with finitely many matrix coefficients pass from the
original algebra to the standard corner. In particular any compressed
centralizer element is fixed by the modular group of the corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Corner

open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} (c : Corner M Ω)

abbrev point : c.K := ⟨Ω, c.home⟩

theorem star_compress (X : H →L[ℂ] H) : star (c.compress X) = c.compress (star X) :=
  Support.compress_star c.K X

theorem inner_compress (u v : c.K) (X : H →L[ℂ] H) :
    ⟪u, c.compress X v⟫_ℂ = ⟪u.val, X v.val⟫_ℂ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u _

theorem compress_val {X : H →L[ℂ] H} (hx : X ∈ M) (hr : X Ω ∈ rightOrbit M Ω) (v : c.K) :
    (c.compress X v).val = X v.val :=
  Submodule.starProjection_eq_self_iff.mpr (c.preserve hx hr v.property)

/-- Only forward support preservation is needed for this multiplication. -/
theorem compress_prod (X : H →L[ℂ] H) {Y : H →L[ℂ] H} (hy : Y ∈ M)
    (hr : Y Ω ∈ rightOrbit M Ω) :
    c.compress X * c.compress Y = c.compress (X * Y) := by
  apply ContinuousLinearMap.ext
  intro v
  change c.K.toSubmodule.orthogonalProjectionOnto (X (c.compress Y v).val) =
    c.K.toSubmodule.orthogonalProjectionOnto (X (Y v.val))
  rw [c.compress_val hy hr]

/-- Transfer an identity involving finitely many images without a
uniform operator bound or a full lifting theorem. -/
theorem transfer {ι : Type} [Fintype ι] (v : ι → c.K)
    {D : Set (ι → c.K)} (hd : IsClosed D)
    (h : ∀ X ∈ M, (fun i => c.compress X (v i)) ∈ D)
    {Y} (hy : Y ∈ c.algebra) : (fun i => Y (v i)) ∈ D := by
  rw [← hd.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨X, hx, hh⟩ := c.approx_family hy v he
  refine ⟨_, h X hx, ?_⟩
  rw [dist_comm]
  exact (dist_pi_lt_iff he).mpr fun i => (hh i).1

/-- Centrality descends even if the state is singular. -/
theorem central {A : H →L[ℂ] H} (hc : Central M Ω A) :
    Central c.algebra c.point (c.compress A) := by
  intro Y hy
  let v : Bool → c.K := fun i => if i then c.point else c.compress A c.point
  let D : Set (Bool → c.K) := {z |
    ⟪c.point,c.compress A (z true)⟫_ℂ = ⟪c.point,z false⟫_ℂ}
  have hd : IsClosed D := isClosed_eq (by fun_prop) (by fun_prop)
  apply c.transfer v hd _ hy
  intro X hx
  obtain ⟨Z, hz, he⟩ := c.restrict_action hx
  obtain ⟨hu, hv⟩ := he c.point
  change ⟪c.point, c.compress A (c.compress X c.point)⟫_ℂ =
    ⟪c.point, c.compress X (c.compress A c.point)⟫_ℂ
  rw [c.inner_compress, ← hu, ← ContinuousLinearMap.adjoint_inner_left (c.compress X),
    ← ContinuousLinearMap.star_eq_adjoint (c.compress X), c.inner_compress, ← hv,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  exact hc Z hz

theorem fixed {A : H →L[ℂ] H} (ha : A ∈ M) (hc : Central M Ω A) (t : ℝ) :
    flow c.cyclic c.dual t (c.compress A) = c.compress A :=
  flow_fixed c.cyclic c.dual (c.mem ha) (c.central hc) t

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Corner
end
