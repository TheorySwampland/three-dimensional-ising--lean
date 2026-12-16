module

public import UniqueCFT.Model.Loop.ContactChart
public import UniqueCFT.Model.Loop.UnitContact

/-!
All nine conditional readings of the measured loop transfer at unit
orbit radius. Their exceptional widths are countable and independent
of the physical scale used to translate the observation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Real Entropy Entropy.Sweep Entropy.Pulse Entropy.Sweep.ArcLoop
open Entropy.Sweep.Inner.Saturation GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}

namespace Entropy.Sweep.ArcLoop

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {m : ℝ} {both : Bool} {F G : ℝ → ℝ → Set ℂ}

theorem gap_shape : SweepShape long₁ long₂ gapAngle true :=
  ⟨gap_resize.1,gap_resize.2,fun _ h => h.gap_flanks,fun _ h => h.gap_track,
    fun _ h => h.contact_gap⟩

theorem step_shape {j : ℕ} (hj : j ∈ Finset.Ico 4 12) :
    SweepShape (fun d r => stepFirst d r j) (fun d r => stepSecond d r j) (stepAngle j) false :=
  ⟨(step_resize hj).1,(step_resize hj).2,fun _ _ => step_flanks _ _ hj,
    fun _ h => h.step_track hj,fun _ h => h.contact_step hj⟩

theorem SweepShape.transfer (w : SweepShape F G m both) (h : FixedArmLimit hμ hR α t)
    (hα : 0 < α) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ q ∈ Ioo (1/4 : ℝ) (2/3), q ∉ Z →
      ∀ v : ℕ → ℝ, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν v (GNS.unitContact hμ hR) r) →
      (∀ z : ℚ, 0 < q+z → AtRadius ν v (GNS.unitContact hμ hR) (q+z)) →
      CutTransfer (planeEntropy ν) (exp ∘ v) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) (F 1 q) (G 1 q) := by
  obtain ⟨Z,hZ,hf⟩ := w.recovery h
  have he := pair_jumps_countable (GNS.completed_local hμ hR).isotone w.first w.second
  refine ⟨_,hZ.union he,?_⟩
  intro q hq hz v hv ha hp
  have hg := (unit_range hq).toGap
  have hw := w.contact q hg
  have hh := pair_exact h w.first w.second one_pos hw ((w.path q hg).nonempty hg.pos)
    (by rw [div_one]; exact fun hi => hz (Or.inr hi))
  exact hv.regular_transfer hα hw.windows hw.cover_base hw.cover_left hw.cover_right hh
    (hf q hq (fun hi => hz (Or.inl hi)) hh _ ha hp)

end Entropy.Sweep.ArcLoop

theorem GNS.unit_contact_cuts (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hα : 0 < α) : UnitContactCuts hμ hR α := by
  intro v h hr
  obtain ⟨A,hA,hg⟩ := gap_shape.transfer h hα
  choose Z hZ ht using fun j : {j : ℕ // j ∈ Finset.Ico 4 12} => (step_shape j.2).transfer h hα
  refine ⟨_,hA.union (countable_iUnion hZ),?_⟩
  intro q hq hz d _ hp
  have hd := h.translate hα (log d)
  have he := translated_radii hr (log d)
  constructor
  · rw [sub_add_cancel]
    exact hg q hq (fun hi => hz (Or.inl hi)) _ hd he hp
  intro j hj
  rw [sub_add_cancel]
  exact ht ⟨j,hj⟩ q hq (fun hi => hz (Or.inr (mem_iUnion.mpr ⟨_,hi⟩))) _ hd he hp

end UniqueCFT
end
