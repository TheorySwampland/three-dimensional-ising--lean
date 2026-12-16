module

public import UniqueCFT.Model.Loop.ContactBound
public import UniqueCFT.Model.Loop.Arm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The same continuum contact is obtained on all approaches to the
given tangent. The limit is taken after transporting the label law to
a common probability space. Countably many exceptional width ratios
for the two ordinary terms have zero label probability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Real Set MeasureTheory Selection Selection.AngularProbe
open Entropy Entropy.Sweep Entropy.Sweep.ArcLoop Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t u : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P : AngularProfile}
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : AngularProbe P Ξ}

namespace Selection.AngularProbe

def contactValue (Q : AngularProbe P Ξ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) :=
  ∫ z, contactInfo (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
    (innerRadius 0 z) (capRadius 0 z) ∂Q.baseLaw

def contactCuts (Q : AngularProbe P Ξ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (t : ℕ → ℝ) : Prop :=
  ∀ᵐ z ∂Q.baseLaw, ContactCuts (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
    (planeNet (completedGround hμ hR).net) (innerRadius 0 z) (capRadius 0 z)

def contactBound (Q : AngularProbe P Ξ) (ν : CriticalState) (t : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ n in atTop, ∀ᵐ z ∂Q.baseLaw, ArcLoop.ContactBound (planeEntropy ν)
    (exp (t n)) (innerRadius 0 z) (capRadius 0 z) K

theorem contactCuts.of_range (hl : Q.localRadii)
    (h : ∀ R' r : ℝ, R' ∈ Icc (1/4 : ℝ) 6 → r ∈ Icc (1/4 : ℝ) 6 → r ≤ 2*R' →
      ContactCuts (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) R' r) :
    Q.contactCuts hμ hR t := by
  filter_upwards [hl.ae_width Set.countable_empty] with z hz
  exact h _ _ (Ioo_subset_Icc_self hz.2.2.1) (Ioo_subset_Icc_self hz.2.2.2) (cap_small 0 z)

theorem contactBound.of_range (hl : Q.localRadii)
    (h : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ R' r : ℝ, R' ∈ Icc (1/4 : ℝ) 6 →
      r ∈ Icc (1/4 : ℝ) 6 → r ≤ 2*R' → ArcLoop.ContactBound (planeEntropy ν)
      (exp (t n)) R' r K) : Q.contactBound ν t := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,?_⟩
  filter_upwards [hK] with n hn
  filter_upwards [hl.ae_width Set.countable_empty] with z hz
  exact hn _ _ (Ioo_subset_Icc_self hz.2.2.1) (Ioo_subset_Icc_self hz.2.2.2) (cap_small 0 z)

end Selection.AngularProbe

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem contact_ae (hl : Q.localRadii) (ht : Q.contactCuts hμ hR t) :
    ∀ᵐ z ∂Q.baseLaw, Tendsto (fun n => sampledContact (planeEntropy ν) (exp (t n))
      (innerRadius 0 z) (capRadius 0 z)) atTop (𝓝 (contactInfo (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) (innerRadius 0 z) (capRadius 0 z))) := by
  have hq := quarterInfo_mono h.pairs (GNS.vacuum_information R).unit
    (GNS.completed_local hμ hR).isotone
  have hz := hl.ae_width (hq.countable_not_continuousWithinAt.union
    (ringInfo_antitone h).countable_not_continuousWithinAt)
  filter_upwards [hz,ht] with z h₁ h₂
  have hg : Gap (innerRadius 0 z + capRadius 0 z) (capRadius 0 z) :=
    ⟨cap_pos 0 z,by linarith only [cap_small 0 z]⟩
  refine sampledContact_limit h (inner_pos 0 z) (cap_pos 0 z) hg h₁.1 ?_ ?_ h₂
  · exact by_contra fun h' => h₁.2.1 (.inl ⟨h₁.1,h'⟩)
  exact by_contra fun h' => h₁.2.1 (.inr ⟨h₁.1,h'⟩)

theorem contact_limit (hl : Q.localRadii) (d : LoopData P (planeEntropy ν) (log 2))
    (ht : Q.contactCuts hμ hR t) (hb : Q.contactBound ν t) :
    Tendsto (fun n => (Q.column d (t n)).contact) atTop (𝓝 (Q.contactValue hμ hR)) := by
  obtain ⟨K,hk⟩ := hb
  obtain ⟨C,D,_,_,hd⟩ := planeDiskExterior ν
  have hu : ∀ᶠ n in atTop, ∀ᵐ z ∂Q.baseLaw,
      ‖sampledContact (planeEntropy ν) (exp (t n)) (innerRadius 0 z) (capRadius 0 z)‖ ≤
        contactMajorant (log 2) C D K := by
    filter_upwards [hk] with n hn
    filter_upwards [hn,hl.ae_width Set.countable_empty] with z h₁ h₂
    exact h₁.norm d.entropy (regionEntropy_exteriorMonotone (planeLaw ν)) hd (exp_pos _)
      (Ioo_subset_Icc_self h₂.2.2.1) (Ioo_subset_Icc_self h₂.2.2.2) (cap_small 0 z)
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := Q.baseLaw) (l := atTop)
    (F := fun n z => sampledContact (planeEntropy ν) (exp (t n)) (innerRadius 0 z) (capRadius 0 z))
    (fun _ => contactMajorant (log 2) C D K)
    (.of_forall fun n => (Q.contact_test d (t n)).integrable.aestronglyMeasurable)
    hu (integrable_const _) (h.contact_ae hl ht)
  exact hi.congr fun n => (Q.contact_test d (t n)).value

theorem contact_limit_of_subsequence (hl : Q.localRadii)
    (d : LoopData P (planeEntropy ν) (log 2))
    (he : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Q.contactCuts hμ hR (t ∘ φ ∘ ψ) ∧ Q.contactBound ν (t ∘ φ ∘ ψ)) :
    Tendsto (fun n => (Q.column d (t n)).contact) atTop (𝓝 (Q.contactValue hμ hR)) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨θ,_,hm⟩ := strictMono_subseq_of_tendsto_atTop hf
  obtain ⟨ψ,hψ,ht,hb⟩ := he (f ∘ θ) hm
  exact ⟨θ ∘ ψ,(h.subsequence (hm.comp hψ)).contact_limit hl d ht hb⟩

theorem contact_difference (k : FixedArmLimit hμ hR α u) (hl : Q.localRadii)
    (d : LoopData P (planeEntropy ν) (log 2))
    (he : ∀ v, FixedArmLimit hμ hR α v → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Q.contactCuts hμ hR (v ∘ ψ) ∧ Q.contactBound ν (v ∘ ψ)) :
    Tendsto (fun n => (Q.column d (t n)).contact - (Q.column d (u n)).contact) atTop (𝓝 0) := by
  have ht := h.contact_limit_of_subsequence hl d (fun _ hf => he _ (h.subsequence hf))
  have hu := k.contact_limit_of_subsequence hl d (fun _ hf => he _ (k.subsequence hf))
  simpa only [sub_self] using ht.sub hu

end FixedArmLimit
end UniqueCFT
end
