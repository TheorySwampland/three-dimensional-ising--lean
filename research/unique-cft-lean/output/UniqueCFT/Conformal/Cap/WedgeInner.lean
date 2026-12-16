module

public import UniqueCFT.Conformal.Cap.WedgeDual
public import UniqueCFT.Conformal.Diamond.CompletedProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! A common lower algebra for nearby wedges. Translate a fixed
diamond into the wedge with strict surplus in both null coordinates.
Its scalar modular reading and the dual one then bound the readings
of all neighboring wedges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Sector Diamond Diamond.Future Diamond.Domain GNS.Spectrum
open Filter Set
open scoped Topology Real

theorem projection_nonneg {x : Point 2} (hx : x ∈ openFutureCone 2) (θ : ℝ) :
    0 ≤ projection θ (nullFrame x) := by
  have hp := future_pair (x := x) ⟨hx.1.le,hx.2.le⟩ (ray_future (θ+π))
  simp [Fin.sum_univ_succ,ray,Real.cos_add_pi,Real.sin_add_pi] at hp
  rw [projection_frame]
  linarith only [hp]

theorem projection_bound {d : ℝ} {x : Point 2} (hx : x ∈ region (-d) (2*d))
    (θ : ℝ) : projection θ (nullFrame x) ∈ Icc (-d) d := by
  have h₁ := projection_nonneg hx.1 θ
  have h₂ := projection_nonneg hx.2 θ
  rw [projection_frame]
  simp [projection_frame,time] at h₁ h₂
  constructor <;> linarith! only [h₁,h₂]

/-- The interior displacement depends on the reference angle, but
not on the perturbation angle or on the vector. -/
theorem exists_displaced (s b θ d : ℝ) :
    ∃ z : Point 2, ∀ᶠ φ in 𝓝 θ,
      nullFrame '' ((fun y => y+z) '' region (-d) (2*d)) ⊆ wedge s b φ := by
  let z := nullFrame.symm (rotate θ (d-s+1,0,b+d+1))
  have hs : projection θ (nullFrame z) < s-d := by
    rw [show nullFrame z = _ from nullFrame.apply_symm_apply _,projection_rotate]
    dsimp only
    linarith
  have hb : b+d < projection (θ+π) (nullFrame z) := by
    rw [show nullFrame z = _ from nullFrame.apply_symm_apply _,opposite_rotate]
    exact lt_add_one _
  have hc : Continuous (fun t : ℝ => projection t (nullFrame z)) := by
    unfold projection
    fun_prop
  have hd := hc.comp (continuous_id.add_const π)
  refine ⟨z,?_⟩
  filter_upwards [(hc.tendsto θ).eventually (gt_mem_nhds hs),
    (hd.tendsto θ).eventually (lt_mem_nhds hb)] with φ hφ hφ'
  change projection φ (nullFrame z) < s-d at hφ
  change b+d < projection (φ+π) (nullFrame z) at hφ'
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have ha (ψ : ℝ) : projection ψ (nullFrame (x+z)) =
      projection ψ (nullFrame x) + projection ψ (nullFrame z) := by
    simp only [projection_frame,Pi.add_apply]
    ring
  rw [wedge,Set.mem_ofPred_eq,ha,ha]
  exact ⟨by linarith only [hφ,(projection_bound hx φ).2],
    by linarith only [hφ',(projection_bound hx (φ+π)).1]⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

abbrev displaced (d : ℝ) (z : Point 2) :=
  Wedge.conjugate (GNS.translationUnitary R z) (completed hμ hR (-d) (2*d))

theorem wedge_lower (s b θ d : ℝ) :
    ∃ z : Point 2, ∀ᶠ φ in 𝓝 θ, displaced hμ hR d z ≤ face hμ hR s b φ := by
  obtain ⟨z,hz⟩ := exists_displaced s b θ d
  refine ⟨z,hz.mono fun φ hφ => ?_⟩
  rw [displaced,completed,completed_translate]
  exact (completedGround hμ hR).net.mono hφ

theorem wedge_upper (s b θ d : ℝ) :
    ∃ z : Point 2, ∀ᶠ φ in 𝓝 θ, face hμ hR s b φ ≤ (displaced hμ hR d z).commutant := by
  obtain ⟨z,hz⟩ := wedge_lower hμ hR b s (θ+π) d
  refine ⟨z,?_⟩
  filter_upwards [(continuous_id.add_const π).continuousAt.eventually hz] with φ hφ
  change displaced hμ hR d z ≤ face hμ hR b s (φ+π) at hφ
  rw [← wedge_duality] at hφ
  intro X hX
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (hφ hY) X hX).symm

end UniqueCFT.Cap
end
