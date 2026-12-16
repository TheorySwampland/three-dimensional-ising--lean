module

public import UniqueCFT.Conformal.Cap.WedgeDual
public import UniqueCFT.Conformal.Sector.Limit
import Mathlib.Tactic.FunProp

/-! Local generation and wedge duality control the two real
subspaces in the modular compression. The angle varies continuously,
with no nesting or differentiability assumption on rotated vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Sector GNS.Spectrum
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion Filter Set
open scoped Topology Real

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem wedge_core (s b θ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    CoreFor (eventual (fun φ => face hμ hR s b (f φ)) (𝓝 θ)) (face hμ hR s b (f θ)) := by
  apply LocalLower.core (P := (completedGround hμ hR).net) _ (wedge_open _ _ _)
  intro x hx
  obtain ⟨U,V,hu,ha,hv,hx',hv'⟩ := mem_nhds_prod_iff'.mp
    ((wedge_graph_open s b).mem_nhds
      (show (f θ,x) ∈ {z : ℝ × Wedge.Point | z.2 ∈ wedge s b z.1} from hx))
  refine ⟨V,hv,hx',?_⟩
  filter_upwards [(hf.tendsto θ) (hu.mem_nhds ha)] with φ hφ
  exact (completedGround hμ hR).net.mono fun y hy =>
    hv' (show (f φ,y) ∈ U ×ˢ V from ⟨hφ,hy⟩)

theorem wedge_compression (s b θ : ℝ)
    (h : StandardAt (face hμ hR s b θ) (GNS.vacuum R)) :
    StrongOp (fun φ => compression (localSpace (face hμ hR s b φ) (GNS.vacuum R)))
      (𝓝 θ) (compression (localSpace (face hμ hR s b θ) (GNS.vacuum R))) := by
  apply compression_limit (S := standard h.1 h.2)
  · exact eventual_inner (wedge_core hμ hR s b θ continuous_id) _
  · change (localSpace (face hμ hR s b θ) (GNS.vacuum R)).symplComp ≤ _
    rw [← localSpace_commutant h.1]
    have hc : CoreFor (eventual (fun φ => (face hμ hR s b φ).commutant) (𝓝 θ))
        (face hμ hR s b θ).commutant := by
      simp only [wedge_duality]
      exact wedge_core hμ hR b s θ (continuous_id.add_const π)
    refine (eventual_inner hc _).trans ?_
    intro x hx
    exact innerLimit_of_tendsto (mem_innerLimit.mp hx)
      (Eventually.of_forall fun i => commutant_le (face hμ hR s b i) _ (proj_mem _ _))

end UniqueCFT.Cap
end
