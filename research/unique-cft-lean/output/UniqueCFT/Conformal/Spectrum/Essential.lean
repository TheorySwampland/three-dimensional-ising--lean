module

public import UniqueCFT.Conformal.Spectrum.FieldCore
public import UniqueCFT.Conformal.Domain.SharpGNS
public import UniqueCFT.Entropy.Planar.Partition.Span

/-! Essential self-adjointness on the original Wightman word domain
and a weak criterion for containment of the generated local algebra.
The closure is identified using only the positive-time estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open Entropy.PulseWord.Algebra Diamond.Domain
open scoped InnerProductSpace

variable {R : WightmanFamily 2} {f : RealTest}

def Essential (R : WightmanFamily 2) (f : RealTest) : Prop :=
  ∀ x y : space R,
    (∀ u : List RealTest, ⟪vector R (f :: u),x⟫_ℂ = ⟪vector R u,y⟫_ℂ) →
      Double.pair x y ∈ graph R f

def EssentialFields (R : WightmanFamily 2) : Prop :=
  ∀ f : RealTest, HasCompactSupport (⇑f) → Essential R f

theorem adjoint_word {x y : space R}
    (h : ∀ u : List RealTest, ⟪vector R (f :: u),x⟫_ℂ = ⟪vector R u,y⟫_ℂ)
    {v : Double.Space (space R)} (hv : v ∈ graph R f) :
    ⟪v.snd,x⟫_ℂ = ⟪v.fst,y⟫_ℂ := by
  refine graph_induction R (P := fun z => ⟪z.snd,x⟫_ℂ = ⟪z.fst,y⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) h ?_ ?_ ?_ hv
  · simp
  · intro u v hu hv
    simp only [WithLp.add_fst, WithLp.add_snd, inner_add_left, hu, hv]
  · intro c u hu
    simp only [WithLp.smul_fst, WithLp.smul_snd, inner_smul_left, hu]

theorem essential_of_heat {A : space R → space R}
    (F : Magnetic.Seed (positiveSpectrum R Diamond.time time_future) A)
    (hc : Magnetic.SmallCommutator (timeHeat R) A) (hm : Magnetic.Matches R f A) :
    Essential R f := by
  let hU := positiveSpectrum R Diamond.time time_future
  let T : TestField (timeHeat R) f (Magnetic.extension (timeHeat R) A) :=
    ⟨F.closed hc,hm⟩
  have hp (z : space R) (hz : z ∈ Magnetic.core (timeHeat R)) :
      Double.pair z (A z) ∈ graph R f := by
    have he := (Magnetic.extension_core hU F.symmetric hz).2
    have hd : z ∈ (timeGroup R Diamond.time).generatorDomain := by
      obtain ⟨t,ht,x,rfl⟩ := hz
      exact timeHeat_mem R Diamond.time ht x
    exact he ▸ field_core T hd
  intro x y hxy
  have ha : (x,y) ∈ Magnetic.adjoint (timeHeat R) A :=
    fun z hz => adjoint_word hxy (hp z hz)
  change (x,y) ∈ Magnetic.adjoint (groupHeat hU) A at ha
  rw [← Magnetic.close_adjoint hU F.symmetric hc] at ha
  refine closure_minimal ?_
    ((graph_closed R f).preimage (WithLp.prod_continuous_toLp 2 (space R) (space R))) ha
  rintro _ ⟨z,hz,rfl⟩
  exact hp z hz

theorem essential_of_test {A : space R → space R}
    {N : ℝ → LocalAlgebra (GNS.vacuum R)} (T : Magnetic.Test N f A) : Essential R f :=
  essential_of_heat T.base (T.base.small T.variation) T.boundary

def Weak (R : WightmanFamily 2) (f : RealTest) (B : space R →L[ℂ] space R) : Prop :=
  ∀ u v : List RealTest,
    ⟪B (vector R v),vector R (f :: u)⟫_ℂ = ⟪B (vector R (f :: v)),vector R u⟫_ℂ

theorem Essential.strong (h : Essential R f) {B : space R →L[ℂ] space R} (hb : Weak R f B)
    {z : Double.Space (space R)} (hz : z ∈ graph R f) :
    Double.diag B z ∈ graph R f := by
  refine graph_induction R (P := fun v => Double.diag B v ∈ graph R f)
    ((graph_closed R f).preimage (Double.diag B).continuous) (fun v => ?_) ?_ ?_ ?_ hz
  · refine h (B (vector R v)) (B (vector R (f :: v))) (fun u => ?_)
    exact (inner_conj_symm ..).symm.trans
      ((congrArg (starRingEnd ℂ) (hb u v)).trans (inner_conj_symm ..))
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x hx
    rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem localAlg_le {O : Set (Point 2)} {M : VonNeumannAlgebra (space R)}
    (he : EssentialFields R)
    (hw : ∀ B ∈ M.commutant, ∀ f, Supported O f → Weak R f B) : localAlg R O ≤ M := by
  intro X hX
  have hm : X ∈ M.commutant.commutant := by
    apply Entropy.Planar.Partition.commute_of_projections
    intro B hB hp
    exact (mem_localAlg R).mp hX B ⟨hp.isSelfAdjoint,
      fun f hf _ hz => (he f hf.1).strong (hw B hB f hf) hz⟩
  rwa [VonNeumannAlgebra.commutant_commutant] at hm

end UniqueCFT.GNS.Spectrum.Edge
end
