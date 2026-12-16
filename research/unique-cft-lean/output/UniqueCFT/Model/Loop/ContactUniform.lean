module

public import UniqueCFT.Model.Loop.Contact
public import UniqueCFT.Lattice.Loop.ContactRadius
public import UniqueCFT.Lattice.Curve.BridgeBound
import Mathlib.Tactic.Linarith

/-! A common upper estimate for all conditional readings on a single
extracted mesh. The two radii selected after extraction are fixed for
the entire angular experiment. Their terminal costs both converge to the
same recovered finite-arm contact at dimensionless lengths three. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Real Set Entropy Entropy.Sweep Entropy.Sweep.ArcLoop
open Entropy.Sweep.Inner.Saturation Entropy.Pulse GNS.Spectrum Selection
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t u : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P : AngularProfile}
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : AngularProbe P Ξ} {q : ℝ → ℝ → ℝ}

namespace Entropy.Sweep.ArcLoop

theorem TrackBridges.contact_bound (hgeo : TrackBridges)
    (ht : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ R r : ℝ, R ∈ Icc (1/4 : ℝ) 6 →
      r ∈ Icc (1/4 : ℝ) 6 → r ≤ 2*R → ArcLoop.ContactBound (planeEntropy ν)
      (exp (t n)) R r K := by
  obtain ⟨ρ,ρ₂,hρ,hρ₂,hb⟩ := hgeo.uniform ht
  obtain ⟨C,_,hc⟩ := Curve.exists_bridge_reading ν
  let D := max C (q 3 3 + 1)
  have hD : q 3 3 < D := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨gatePrice ρ ρ₂ * D,?_⟩
  filter_upwards [(terminal_limit hρ).eventually_le_const hD,
    (terminal_limit hρ₂).eventually_le_const hD] with n hn hn'
  have he {A B : Set ℂ} (hp : ContactPair A B)
      (h : PairBridge (fun x => x = ρ ∨ x = ρ₂) (gatePrice ρ ρ₂) A B) :
      sampledPair (planeEntropy ν) (exp (t n)) A B ≤ gatePrice ρ ρ₂ * D := by
    have hA : Window A := ⟨hp.first.measurableSet,hp.bounded_first⟩
    have hB : Window B := ⟨hp.second.measurableSet,hp.bounded_second⟩
    refine hc (exp_pos _) ?_ (le_max_left _ _) h (hA.inter hB) (hA.sdiff hB) (hB.sdiff hA)
    intro r _ hr
    rcases hr with rfl | rfl
    · exact hn
    exact hn'
  intro R r hR hr hl
  have h := contact_range hR hr hl
  exact ⟨he h.toGap.contact_gap (hb h).gap,
    fun j hj => he (h.toGap.contact_step hj) ((hb h).step j hj)⟩

end Entropy.Sweep.ArcLoop

namespace Selection.AngularProbe

theorem contactBound.of_radii (hl : Q.localRadii) (hgeo : TrackBridges)
    (ht : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r) :
    Q.contactBound ν t :=
  contactBound.of_range hl (hgeo.contact_bound ht)

end Selection.AngularProbe

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem contact_uniform (hl : Q.localRadii) (hα : 0 < α) (hgeo : TrackBridges) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν (t ∘ ψ) (GNS.unitContact hμ hR) r) ∧
      Q.contactBound ν (t ∘ ψ) := by
  obtain ⟨ψ,hψ,hr⟩ := h.extract hα
  exact ⟨ψ,hψ,hr,Selection.AngularProbe.contactBound.of_radii hl hgeo hr⟩

theorem contact_difference_of_radii (k : FixedArmLimit hμ hR α u)
    (hl : Q.localRadii) (hα : 0 < α) (hgeo : TrackBridges)
    (d : LoopData P (planeEntropy ν) (log 2))
    (he : ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν v (GNS.unitContact hμ hR) r) →
      Q.contactCuts hμ hR v) :
    Tendsto (fun n => (Q.column d (t n)).contact - (Q.column d (u n)).contact) atTop (𝓝 0) := by
  apply h.contact_difference k hl d
  intro v hv
  obtain ⟨ψ,hψ,hr,hb⟩ := hv.contact_uniform hl hα hgeo
  exact ⟨ψ,hψ,he _ (hv.subsequence hψ) hr,hb⟩

end FixedArmLimit
end UniqueCFT
end
