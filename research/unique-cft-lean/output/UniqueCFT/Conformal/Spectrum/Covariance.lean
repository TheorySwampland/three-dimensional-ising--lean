module

public import UniqueCFT.Conformal.Spectrum.Net
public import UniqueCFT.Conformal.Diamond.NullFrame

/-! Any unitary relabeling the original real words transports the
closed graphs and the algebras of regions. The only geometric condition
is the equivalence of support under that relabeling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open Entropy.PulseWord.Algebra Geometry.Wedge

variable {R : WightmanFamily 2} {U : Motion (space R)} {σ : RealTest ≃ RealTest}
    {O V : Set (QFTInfra.Foundation.Point 2)}

def Relabel (R : WightmanFamily 2) (U : Motion (space R)) (σ : RealTest ≃ RealTest) : Prop :=
  ∀ u : List RealTest, U (vector R u) = vector R (u.map σ)

theorem Relabel.symm (hu : Relabel R U σ) : Relabel R U.symm σ.symm := by
  intro u
  apply U.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hu, List.map_map]
  simp

theorem Relabel.graph_map (hu : Relabel R U σ) {f : RealTest}
    {z : Double.Space (space R)} (hz : z ∈ graph R f) :
    Double.diag U.toContinuousLinearEquiv.toContinuousLinearMap z ∈ graph R (σ f) := by
  let A := Double.diag U.toContinuousLinearEquiv.toContinuousLinearMap
  refine graph_induction R (P := fun w => A w ∈ graph R (σ f))
    ((graph_closed R _).preimage A.continuous) (fun u => ?_) ?_ ?_ ?_ hz
  · change Double.pair (U (vector R u)) (U (vector R (f :: u))) ∈ _
    rw [hu,hu,List.map_cons]
    exact letter_mem R _ _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

theorem Relabel.guard_map (hu : Relabel R U σ)
    (hv : ∀ f, Supported V f → Supported O (σ.symm f))
    {B : space R →L[ℂ] space R} (hb : B ∈ guards R O) :
    U.conjStarAlgEquiv B ∈ guards R V := by
  refine ⟨?_,fun f hf z hz => ?_⟩
  · change star (U.conjStarAlgEquiv B) = _
    exact (U.conjStarAlgEquiv.map_star' B).symm.trans
      (congrArg U.conjStarAlgEquiv hb.1.star_eq)
  have hh := hu.graph_map (hb.2 _ (hv f hf) _ (hu.symm.graph_map hz))
  rw [Equiv.apply_symm_apply] at hh
  exact hh

theorem Relabel.localAlg (hu : Relabel R U σ)
    (hv : ∀ f, Supported O f ↔ Supported V (σ f)) :
    conjugate U (localAlg R O) = localAlg R V := by
  apply VonNeumannAlgebra.ext
  intro A
  rw [mem_conjugate, mem_localAlg, mem_localAlg]
  have h₁ (f : RealTest) (hf : Supported V f) : Supported O (σ.symm f) :=
    (hv _).mpr (by simpa only [Equiv.apply_symm_apply] using hf)
  constructor
  · intro ha B hb
    apply U.conjStarAlgEquiv.symm.injective
    rw [map_mul,map_mul]
    exact ha _ (hu.symm.guard_map (fun f => (hv f).mp) hb)
  · intro ha B hb
    apply U.conjStarAlgEquiv.injective
    rw [map_mul,map_mul]
    change U.conjStarAlgEquiv B * U.conjStarAlgEquiv (U.conjStarAlgEquiv.symm A) =
      U.conjStarAlgEquiv (U.conjStarAlgEquiv.symm A) * U.conjStarAlgEquiv B
    rw [StarAlgEquiv.apply_symm_apply]
    exact ha _ (hu.guard_map h₁ hb)

theorem supported_precompose (g : QFTInfra.Foundation.Point 2 ≃ₜ QFTInfra.Foundation.Point 2)
    {f f' : RealTest} (he : ∀ x, f' x = f (g.symm x)) :
    Supported O f ↔ Supported (g '' O) f' := by
  have hr : ⇑f' = ⇑f ∘ ⇑g.symm := funext he
  have hl : ⇑f = ⇑f' ∘ ⇑g := funext fun x => by simp [hr]
  constructor
  · intro hf
    constructor
    · rw [hr]
      exact hf.1.comp_homeomorph _
    · rw [hr, tsupport_comp_eq_preimage]
      exact fun x hx => ⟨g.symm x,hf.2 hx,g.apply_symm_apply x⟩
  · intro hf
    constructor
    · rw [hl]
      exact hf.1.comp_homeomorph _
    · rw [hl, tsupport_comp_eq_preimage]
      intro x hx
      obtain ⟨y,hy,heq⟩ := hf.2 hx
      exact g.injective heq ▸ hy

end UniqueCFT.GNS.Spectrum.Edge
end
