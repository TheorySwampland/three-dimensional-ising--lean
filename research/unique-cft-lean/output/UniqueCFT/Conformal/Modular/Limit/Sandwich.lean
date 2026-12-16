module

public import UniqueCFT.Conformal.Modular.Limit.Base
public import UniqueCFT.Analysis.Modular.Limit.Decreasing

/-!
# Moving upper and lower bounds for a local algebra

A small translation or a change of rest frame is allowed on each side.
The upper algebras need only have the target as their intersection, and
any collection of eventual interior operators passing the commutant test
supplies the other side.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Geometry.Wedge Filter
open scoped Topology

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {l : Filter ι}
    {N : ι → VonNeumannAlgebra E} {B : κ → VonNeumannAlgebra E}
    {U V : ι → Motion E}

theorem inner_of_conjugate (hu : ToIdentity U l) (hf : ∀ i, U i Ω = Ω)
    (h : localSpace M Ω ≤ innerLimit (fun i => localSpace (conjugate (U i) (N i)) Ω) l) :
    localSpace M Ω ≤ innerLimit (fun i => localSpace (N i) Ω) l := by
  intro x hx
  let K := fun i => localSpace (conjugate (U i) (N i)) Ω
  have hp : Tendsto (fun i => proj (K i) x) l (𝓝 x) := mem_innerLimit.mp (h hx)
  apply innerLimit_of_tendsto (hu.inv.apply hp)
  apply Eventually.of_forall
  intro i
  apply (localSpace_covariant (U i) (N i) Ω _).mpr
  rw [hf]
  change U i ((U i).symm (proj (K i) x)) ∈ K i
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact proj_mem _ _

theorem upper_of_bounds (hv : ToIdentity V l) (hf : ∀ i, V i Ω = Ω)
    (hb : IsGLB (Set.range B) M)
    (hu : ∀ j, ∀ᶠ i in l, conjugate (V i) (N i) ≤ B j) :
    localSpace M.commutant Ω ≤ innerLimit (fun i => localSpace (N i).commutant Ω) l := by
  apply inner_of_conjugate hv hf
  simp only [← conjugate_commutant]
  exact eventual_inner (commutant_core hb hu) Ω

theorem sandwich {D : Geometry.Wedge.Modular E}
    (h : Realized D M) (k : ∀ i, Realized D (N i))
    (hu : ToIdentity U l) (huΩ : ∀ i, U i D.vacuum = D.vacuum)
    (hv : ToIdentity V l) (hvΩ : ∀ i, V i D.vacuum = D.vacuum)
    (hi : CoreFor (eventual (fun i => conjugate (U i) (N i)) l) M)
    (hb : IsGLB (Set.range B) M)
    (ho : ∀ j, ∀ᶠ i in l, conjugate (V i) (N i) ≤ B j)
    {r : ℝ} (hr : 0 < r) :
    StrongLimit (fun i => D.boost (N i) r) l (D.boost M r) := by
  simp only [fun i => (k i).boost r hr, h.boost r hr]
  exact algebra_motion_limit h.cyclic h.cocyclic (fun i => (k i).cyclic)
    (fun i => (k i).cocyclic)
    (inner_of_conjugate hu huΩ (eventual_inner hi _))
    (upper_of_bounds hv hvΩ hb ho) _

end UniqueCFT.Modular
end
