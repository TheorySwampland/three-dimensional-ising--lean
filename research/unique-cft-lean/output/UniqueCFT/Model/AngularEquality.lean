module

public import UniqueCFT.Model.AngularInput
public import UniqueCFT.Model.MaskedSaturation
public import UniqueCFT.Lattice.Inner.Saturation.Restore
public import UniqueCFT.Lattice.FiniteArm.Diagonal
import UniqueCFT.Lattice.FiniteArm.Envelope
public import UniqueCFT.Selection.Loop.QuietShift

/-!
# An actual tangent selected by the angular derivative

A single bounded change of the center gives equality of the retained
slope and strip readings. Its subsequential field law supplies all
physical tests and both budgets. Once this law is fixed under scaling,
it is the original limiting law, even when the displacements oscillate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set Real MeasureTheory Selection Selection.FiniteArm
open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Inner.Saturation GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {R : WightmanFamily 2}
    {P : AngularProfile} {C δ K : ℝ} {T k : ℕ → ℕ} {t : ℕ → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ} {Z : ℕ → MotionPoint → ℝ}

structure RetainedTangent (ν : CriticalState) (p : NormalizationTest) (P : AngularProfile)
    (C : ℝ) (k : ℕ → ℕ) (t : ℕ → ℝ) (μ : FieldLaw) : Prop where
  fine : Tendsto k atTop atTop
  late : Tendsto t atTop atTop
  field : IsSubsequentialScalingLimit ν p (fun j => exp (-t j)) μ
  slope : Tendsto (fun j => retainedReading ν P.α P.p C (P.scale (k j)) (t j)) atTop
    (𝓝 (stripAverage physicalStrip P.α μ))

namespace AngularInput

/-- A vanishing derivative at a point does not require flatness on
any interval. A zero-width observation window suffices for the shift. -/
theorem equality_shift (h : AngularInput ν P I Z) (hr : Reserve P.p h.reserve P.η)
    (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop atTop)
    (hl : ∀ᶠ j in atTop, (T (k j) : ℝ) ≤ t j)
    (hd : Tendsto (fun j => deriv (P.table (k j)) (t j)) atTop (𝓝 0)) :
    ∃ ξ : ℕ → ℝ, (∀ j, ξ j ∈ Icc P.a P.b) ∧
      Tendsto (fun j => retainedReading ν P.α P.p h.reserve (P.scale (k j)) (t j + ξ j)
        - pairReading ν P.α (t j + ξ j)) atTop (𝓝 0) := by
  have hq : QuietSequence P.table T (fun _ => 0) k t := by
    refine ⟨ht,by simpa only [Nat.cast_zero,mul_zero,add_zero] using hl,hd,?_⟩
    intro ε he
    filter_upwards with j u hu
    have hu' : u = t j := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [Nat.cast_zero] using hu))
    rwa [hu',sub_self,abs_zero]
  obtain ⟨_,_,hδ,_,_,hlo⟩ := h.lower
  exact h.transport.quiet_shift hk hq hlo hδ (hr.reading_antitone ν P.kernel)

/-- The shifted law already comes with an implication identifying
it with the original law as soon as its own scale covariance is proved. -/
theorem equality_tangent (h : AngularInput ν P I Z) (hr : Reserve P.p h.reserve P.η)
    (he : lawProfile μ ∈ equalitySet (magneticOrbit ν p) P.table T) :
    ∃ (k : ℕ → ℕ) (t : ℕ → ℝ) (η : FieldLaw),
      RetainedTangent ν p P h.reserve k t η ∧ (IsFixedTangent p η → η = μ) := by
  obtain ⟨i,u,hi,hu,hl,hd,hm⟩ := he
  obtain ⟨ξ,hξ,hgap⟩ := h.equality_shift hr hi hu hl hd
  let v (j : ℕ) := u j + ξ j
  have hv : Tendsto v atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hu.eventually (eventually_ge_atTop (b-P.a))] with j hj
    unfold v
    linarith only [hj,(hξ j).1]
  obtain ⟨l,z,m,ht⟩ := magneticOrbit_compactTail ν p v hv
  have hlate := hv.comp m.tendsto_atTop
  obtain ⟨η,hη,rfl⟩ := exists_law_of_magneticOrbit_tendsto hlate ht
  have hstrip := (physical_strip ν p).average P.kernel hlate ht
  refine ⟨i ∘ l,v ∘ l,η,⟨hi.comp m.tendsto_atTop,hlate,hη,?_⟩,?_⟩
  · have hs := (hgap.comp m.tendsto_atTop).add hstrip
    simpa only [Function.comp_apply,pairReading,sub_add_cancel,zero_add,v] using hs
  · intro hf
    obtain ⟨Δ,hs⟩ := (fixed_iff_scale_covariant hη).mp hf
    have hback := magneticOrbit_tendsto_of_bounded_shift (s := u ∘ l) hlate ht hs
      ⟨max |P.a| |P.b|,Eventually.of_forall fun j => by
        simp only [Function.comp_apply,v,sub_add_cancel_left,abs_neg]
        exact shiftFactor.bound (hξ (l j))⟩
    exact injective_lawProfile (tendsto_nhds_unique hback (hm.comp m.tendsto_atTop))

end AngularInput

namespace RetainedTangent

variable (h : RetainedTangent ν p P C k t μ) (hr : Reserve P.p C P.η)
include h hr

theorem net_budget (hR : IsWightmanReconstruction μ R) :
    NetBudget (GNS.vacuum R) (planeNet (completedGround h.field hR).net)
      P.α (stripAverage physicalStrip P.α μ) := by
  have hw := (GNS.physical_window_trials h.field hR h.field (tendsto_exp_atTop.comp h.late)
    (Eventually.of_forall fun j => exp_neg _)).2
  rw [← GNS.reconstructed_plane h.field hR] at hw
  exact hw.masked_budget ν (GNS.vacuum_information R).unit (GNS.completed_local h.field hR)
    (GNS.completed_rigid h.field hR) (fun r _ => GNS.completed_cover h.field hR r) h.late
    (w := fun j => retainedWeight P.p C (P.scale (k j))) (ε := fun j => P.scale (k j))
    (fun _ => (hr.retained (P.admissible _)).valid) (fun _ => (P.admissible _).1.le)
    ((P.small.mono_right nhdsWithin_le_nhds).comp h.fine) P.kernel h.slope

theorem secants (hd : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν P.α P.p C P.η δ K) :
    ∃ g : ℝ → ℝ, Budget P.α (stripAverage physicalStrip P.α μ) g ∧
      ∀ᵐ s, SecantBound ν t s (g s) :=
  hl.diagonal hr hd hK h.fine h.slope

end RetainedTangent
end UniqueCFT
end
