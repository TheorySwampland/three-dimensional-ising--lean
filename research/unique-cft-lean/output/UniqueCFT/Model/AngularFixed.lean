module

public import UniqueCFT.Model.AngularEquality
public import UniqueCFT.Model.TrialHeight
public import UniqueCFT.Model.SecantBudget
public import UniqueCFT.Model.FiniteArm.Result

/-!
# The equality law of the lattice angular potential

Use fixed-length deletion to build the cost estimates, and the retained
contact identity for the strip comparison. The recovered law and the
law used in all physical estimates coincide.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set GNS.Spectrum Entropy Entropy.Pulse Entropy.Sweep
open Entropy.Sweep.Inner.Saturation Selection Selection.FiniteArm
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {α y x : ℝ}
variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {R : WightmanFamily 2}
    {P : AngularProfile} {C δ K : ℝ} {T k : ℕ → ℕ} {t : ℕ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ} {Z : ℕ → MotionPoint → ℝ}

theorem BalancedTangent.heights (h : BalancedTangent ν p α t μ y x)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) (ha : α < 1/2)
    (hs : PhysicalStages ν p) :
    Magnetic.WindowHeights h.field hR :=
  h.heights_of_stages hR hα ha (hs _ _ R h.field hR (h.isolated_cost hR hα ha)
    (h.thin_control hR hα ha).range)

theorem RetainedTangent.fixed_and_saturated (h : RetainedTangent ν p P C k t μ)
    (hR : IsWightmanReconstruction μ R) (ha : P.α < 1/2)
    (hr : Reserve P.p C P.η) (hd : 0 < δ) (hK : 0 ≤ K)
    (hl : PolygonLoss ν P.α P.p C P.η δ K) (hs : PhysicalStages ν p) :
    IsFixedTangent p μ ∧
      NetSaturation (GNS.vacuum R) (planeNet (completedGround h.field hR).net)
        (physicalStrip μ) := by
  obtain ⟨g,hb,hg⟩ := h.secants hr hd hK hl
  obtain ⟨hu,ht,hw⟩ := GNS.costs_of_secant h.field hR h.late hb ha hg
  have hn := h.net_budget hr hR
  apply GNS.fixed_of_net_budget h.field hR P.kernel hn hu
  refine GNS.trial_rows_of_stages h.field hR hu
    (fun _ _ => GNS.completed_comparison h.field hR (GNS.completed_cuts h.field hR hu) ht _)
    ?_ (hs _ μ R h.field hR hu ht.range)
  apply ae_exp_iff.mp
  filter_upwards [hn.finite] with s he
  exact ⟨_,he.1,hw (Real.exp_pos s)⟩

namespace AngularInput

variable (h : AngularInput ν P I Z) (ha : P.α < 1/2) (hr : Reserve P.p h.reserve P.η)
    (hd : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν P.α P.p h.reserve P.η δ K)
    (hs : PhysicalStages ν p)

include h ha hr hd hK hl hs

theorem equality_fixed (he : lawProfile μ ∈ equalitySet (magneticOrbit ν p) P.table T) :
    IsFixedTangent p μ ∧
    ∃ (a : ℕ → ℝ) (R : WightmanFamily 2) (hμ : IsSubsequentialScalingLimit ν p a μ)
      (hR : IsWightmanReconstruction μ R),
      NetSaturation (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ) := by
  obtain ⟨k,t,η,hη,heq⟩ := h.equality_tangent hr he
  obtain ⟨_,R,hR⟩ := tangent_quantum_field hη.field
  obtain ⟨hf,hz⟩ := hη.fixed_and_saturated hR.reconstruction ha hr hd hK hl hs
  obtain rfl := heq hf
  exact ⟨hf,_,R,hη.field,hR.reconstruction,hz⟩

theorem fixed_on (T : ℕ → ℕ) : FixedOn p (equalitySet (magneticOrbit ν p) P.table T) := by
  intro μ hμ
  have hf := (h.equality_fixed ha hr hd hK hl hs hμ).1
  exact ⟨hf 2 (by norm_num),hf 3 (by norm_num)⟩

end AngularInput
end UniqueCFT
end
