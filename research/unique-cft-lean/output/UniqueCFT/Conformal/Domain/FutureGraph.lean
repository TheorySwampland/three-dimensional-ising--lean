module

public import UniqueCFT.Conformal.Domain.FutureCore
public import UniqueCFT.Conformal.Spectrum.Regular
public import UniqueCFT.Field.GNS.Derivative
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! A vacuum intertwiner for two fields localized in the same future
region intertwines the entire closed word graphs. The only domain
estimate needed concerns the source field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open Filter GNS.Spectrum Entropy.PulseWord.Algebra UniqueCFT.Geometry
open scoped Topology

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Transport of bounded commutant operators. -/
def Carries (T : E →L[ℂ] E) (M : VonNeumannAlgebra E) : Prop :=
  ∀ X ∈ M.commutant, ∃ Y ∈ M.commutant, ∀ z, T (X z) = Y (T z)

theorem carries_of_conjugate {U : Wedge.Motion E} {M : VonNeumannAlgebra E}
    (h : M ≤ Wedge.conjugate U M) :
    Carries U.toLinearIsometry.toContinuousLinearMap M := by
  intro X hX
  have hY : U.conjStarAlgEquiv X ∈ (Wedge.conjugate U M).commutant := by
    rw [Wedge.conjugate_commutant,Wedge.mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hX
  refine ⟨U.conjStarAlgEquiv X,VonNeumannAlgebra.mem_commutant_iff.mpr
    (fun A hA => VonNeumannAlgebra.mem_commutant_iff.mp hY A (h hA)),fun z => ?_⟩
  change U (X z) = U (X (U.symm (U z)))
  rw [U.symm_apply_apply]

end

variable {R : WightmanFamily 2} {O : Set (Point 2)}
    {T : GNS.space R →L[ℂ] GNS.space R} {f g : RealTest}
    {M : VonNeumannAlgebra (GNS.space R)}
    (hM : Edge.localAlg R O ≤ M)
    (hc : Modular.Cyclic M.commutant (GNS.vacuum R))
    (hp : PastStable (Edge.clock R) M)
    (ht : Carries T M) (hv : T (GNS.vacuum R) = GNS.vacuum R)
    (hf : Edge.Supported O f) (hg : Edge.Supported O g)
    (ho : T (GNS.one R f) = GNS.one R g) (F : Edge.Regular R f)

include hM hc hp ht hv hf hg ho F

theorem carries_energy {x : GNS.space R} (hx : x ∈ (Edge.clock R).generatorDomain) :
    Double.pair (T x) (T (F.value x)) ∈ Edge.graph R g := by
  obtain ⟨y,hy,hu,he⟩ := past_core hc hp (GNS.timeGroup_vacuum R Diamond.time) hx
  have hF := F.testField.energy_bound.tendsto hx (fun n => (hy n).1) hu he
  have hl : Tendsto (fun n => Double.pair (T (y n)) (T (F.value (y n)))) atTop
      (𝓝 (Double.pair (T x) (T (F.value x)))) :=
    ((WithLp.prod_continuous_toLp 2 (GNS.space R) (GNS.space R)).tendsto _).comp
      (((T.continuous.tendsto _).comp hu).prodMk_nhds ((T.continuous.tendsto _).comp hF))
  refine (Edge.graph_closed R g).mem_of_tendsto hl (Eventually.of_forall fun n => ?_)
  obtain ⟨hn,X,hX,hx'⟩ := hy n
  obtain ⟨Y,hY,hxy⟩ := ht X hX
  have hmono : M.commutant ≤ (Edge.localAlg R O).commutant :=
    fun _ h => VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA =>
      VonNeumannAlgebra.mem_commutant_iff.mp h A (hM hA)
  have heq : F.value (y n) = X (GNS.one R f) := by
    refine Edge.graph_single (F.mem_graph hn) ?_
    rw [← hx']
    exact Edge.graph_preserved R (hmono hX) hf _ (Edge.letter_mem R f [])
  rw [heq,← hx',hxy,hxy,hv,ho]
  exact Edge.graph_preserved R (hmono hY) hg _ (Edge.letter_mem R g [])

/-- A single equality on the vacuum determines an intertwiner of
closed fields, with no extra assumption about its energy behavior. -/
theorem carries_graph {z : Double.Space (GNS.space R)} (hz : z ∈ Edge.graph R f) :
    Double.diag T z ∈ Edge.graph R g := by
  refine Edge.graph_induction R (P := fun z => Double.diag T z ∈ Edge.graph R g)
    ((Edge.graph_closed R g).preimage (Double.diag T).continuous)
    (fun u => ?_) ?_ ?_ ?_ hz
  · have h := carries_energy hM hc hp ht hv hf hg ho F
      (GNS.vector_mem_generatorDomain R Diamond.time u)
    rw [F.testField.acts] at h
    exact h
  · rw [map_zero]
    exact (Edge.graph R g).zero_mem
  · intro x y hx hy
    rw [map_add]
    exact (Edge.graph R g).add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact (Edge.graph R g).smul_mem c hx

end UniqueCFT.Magnetic
end
