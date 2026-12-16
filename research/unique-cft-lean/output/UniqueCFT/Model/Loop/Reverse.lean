module

public import UniqueCFT.Model.Loop.OpeningReverse
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Lattice.Curve.Reverse

/-! All four complementary windows have duality after erasing the
interfaces. The unbounded conditioning region then has the same lower
bound as a bounded one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real Set Narrow

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {A B U V : Set ℂ}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem exact_outside_add (hu : IsOpen U) (hd : Disjoint A U) (hc : CurveCover (frontier U))
    (he : Exact (planeNet (completedGround hμ hR).net) A) :
    Exact (planeNet (completedGround hμ hR).net) ((closure (A ∪ U))ᶜ ∪ U) := by
  have hi : U ⊆ (closure A)ᶜ := by
    have hs : closure A ⊆ Uᶜ := closure_minimal (fun _ hz => disjoint_left.mp hd hz)
      hu.isClosed_compl
    exact fun _ hz ha => hs ha hz
  apply exact_fill hμ hR (isClosed_closure.isOpen_compl.union hu) isClosed_closure.isOpen_compl
    (union_subset (compl_subset_compl.mpr (closure_mono subset_union_left)) hi) he.outside
  apply hc.mono
  intro z hz
  have h : z ∈ closure (A ∪ U) := by_contra fun hn => hz.2 (.inl hn)
  rw [closure_union] at h
  exact ⟨h.resolve_left hz.1,fun he => hz.2 (.inr (interior_subset he))⟩

theorem exact_reverse (hw : GeneralWindows B U V)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) B U V) :
    ExactUnions (planeNet (completedGround hμ hR).net) (closure (B ∪ U ∪ V))ᶜ U V := by
  refine ⟨he.full.outside,?_,?_,?_⟩
  · rw [union_right_comm B U V]
    exact exact_outside_add hμ hR hw.left
      (disjoint_union_left.mpr ⟨hw.base_left,hw.gap.symm⟩) hw.left_curve he.right
  · exact exact_outside_add hμ hR hw.right
      (disjoint_union_left.mpr ⟨hw.base_right,hw.gap⟩) hw.right_curve he.left
  rw [union_assoc,union_assoc B U V]
  exact exact_outside_add hμ hR (hw.left.union hw.right)
    (disjoint_union_right.mpr ⟨hw.base_left,hw.base_right⟩)
    (cover_union hw.left_curve hw.right_curve) he.base

theorem reverse_transfer (hw : GeneralWindows B U V)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) B U V)
    (ht : Curve.Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
      (planeNet (completedGround hμ hR).net) (closure (B ∪ U ∪ V))ᶜ U V) :
    Curve.Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
      (planeNet (completedGround hμ hR).net) B U V :=
  ht.converges.congr (.of_forall fun _ => (hw.reading_reverse _ (exp_pos _)).symm)
    (charge_reverse hμ hR hw.base hw.left hw.right hw.right_bound hw.base_left hw.base_right
      hw.gap hw.left_curve hw.right_curve he).symm

end GNS

theorem FixedArmLimit.general_lower {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : FixedArmLimit hμ hR α t)
    (hw : GeneralWindows B U V) (he : ExactUnions (planeNet (completedGround hμ hR).net) B U V) :
    LowerCost (fun n => reading (planeEntropy ν) (exp (t n)) B U V)
      (charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) B U V) := by
  rcases hw.base_bound with hb|hb
  · have hh := hw.windows hb
    exact (h.curve_lower_of_exact hh he.base).cost (planeEntropy_submodular ν)
      (fun _ => exp_pos _) hh
  have hd := hw.reverse.windows (hb.subset (compl_subset_compl.mpr
    (subset_union_left.trans (subset_union_left.trans subset_closure))))
  rw [GNS.charge_reverse hμ hR hw.base hw.left hw.right hw.right_bound hw.base_left
    hw.base_right hw.gap hw.left_curve hw.right_curve he]
  simp_rw [hw.reading_reverse _ (exp_pos _)]
  exact (h.curve_lower_of_exact hd he.full.outside).cost (planeEntropy_submodular ν)
    (fun _ => exp_pos _) hd

end UniqueCFT
end
