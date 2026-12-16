module

public import UniqueCFT.Conformal.Modular.Limit.Sandwich

/-!
# A local lower bound for modular convergence

It suffices that each point of the limiting open region have a single
neighborhood eventually included in the moving algebra. The index can
depend on the neighborhood.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Geometry.Wedge Filter

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {l : Filter ι}
    {N : ι → VonNeumannAlgebra E} {B : κ → VonNeumannAlgebra E}
    {U V : ι → Motion E} {R : Set Point} {P : Net E}

def coreCommutant (S : StarSubalgebra ℂ (E →L[ℂ] E)) : VonNeumannAlgebra E where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (S : Set (E →L[ℂ] E))
  centralizer_centralizer' := by simp

theorem mem_coreCommutant {S : StarSubalgebra ℂ (E →L[ℂ] E)} {T : E →L[ℂ] E} :
    T ∈ coreCommutant S ↔ ∀ A ∈ S, A*T = T*A := by
  change T ∈ StarSubalgebra.centralizer ℂ (S : Set (E →L[ℂ] E)) ↔ _
  rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq,
    Set.union_self]
  rfl

def LocalLower (P : Net E) (R : Set Point) (N : ι → VonNeumannAlgebra E)
    (l : Filter ι) : Prop :=
  ∀ p ∈ R, ∃ T, IsOpen T ∧ p ∈ T ∧ ∀ᶠ i in l, P.alg T ≤ N i

theorem LocalLower.core (h : LocalLower P R N l) (hr : IsOpen R) :
    CoreFor (eventual N l) (P.alg R) := by
  have hh : P.alg R ≤ (coreCommutant (eventual N l)).commutant := by
    apply P.generate _ _ hr
    intro p hp
    obtain ⟨T, ht, hpt, he⟩ := h p hp
    refine ⟨T, ht, hpt, ?_⟩
    intro A hA
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro Z hZ
    exact (mem_coreCommutant.mp hZ A (he.mono fun _ hi => hi hA)).symm
  intro Z hZ
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (hh hA) Z (mem_coreCommutant.mpr hZ)).symm

theorem local_sandwich {D : Geometry.Wedge.Modular E}
    (h : Realized D (P.alg R)) (k : ∀ i, Realized D (N i))
    (hr : IsOpen R) (hi : LocalLower P R N l)
    (hv : ToIdentity V l) (hvΩ : ∀ i, V i D.vacuum = D.vacuum)
    (hb : IsGLB (Set.range B) (P.alg R))
    (ho : ∀ j, ∀ᶠ i in l, conjugate (V i) (N i) ≤ B j)
    {r : ℝ} (hp : 0 < r) :
    StrongLimit (fun i => D.boost (N i) r) l (D.boost (P.alg R) r) := by
  have hu : ToIdentity (fun _ : ι => (1 : Motion E)) l := fun _ => tendsto_const_nhds
  refine sandwich h k hu (fun _ => rfl) hv hvΩ ?_ hb ho hp
  simpa only [conjugate_one] using hi.core hr

end UniqueCFT.Modular
end
