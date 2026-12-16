module

public import UniqueCFT.Model.Loop.MeasuredPatch
public import UniqueCFT.Lattice.Curve.MeasuredStage

/-! Measured information on the lattice is bounded by every finite
upper comparison obtained by enclosing the two measured patches. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Planar Entropy.Sweep Entropy.Pulse GNS.Spectrum PulseWord.Algebra
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A L B P X Y : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem stage_upper
    (hA : Window A) (hL : Window L) (hB : Window B) (hP : Window P)
    (h₁ : Disjoint A L) (h₂ : Disjoint B P)
    (u v : Planar.Patch) (hu : A ⊆ u.core) (hv : B ⊆ v.core)
    (hw : closure (A ∪ L) ⊆ u.window) (hy : closure (B ∪ P) ⊆ v.window)
    (hd : Disjoint (closure u.window) (closure v.window))
    {M D : VonNeumannAlgebra (GNS.space R)}
    (hm : GNS.mixed hμ hR u.core u.window ≤ M)
    (hd' : GNS.mixed hμ hR v.core v.window ≤ D)
    (hf : FiniteInfo (GNS.vacuum R) M D)
    {x : ℝ} (hx : mutualInfo (GNS.vacuum R) M D < x) :
    ∀ᶠ n in atTop, Curve.measuredMean (planeLaw ν) (exp (t n)) A L B P < x := by
  let E := canonical (ν := ν) hμ
  have ht : ContactTransfer.MeasuredOuter ν (exp ∘ t) A L B P (GNS.vacuum R)
      (GNS.mixed hμ hR u.core u.window) (GNS.mixed hμ hR v.core v.window) := by
    rw [GNS.mixed_eq hμ hR E u.open_core,GNS.mixed_eq hμ hR E v.open_core,
      ← Wick.orientedPlane_vacuum hμ hR]
    exact (ContactTransfer.measured_stage h.field E (tendsto_exp_atTop.comp h.late)
      (.of_forall fun j => exp_neg (t j)) hA hL hB hP hu hv hw hy hd).transport
      (norm_vacuum _ _) (Wick.orientedPlane hμ hR)
  exact (ht.mono (GNS.vacuum_information R).unit hm hd').upper hf
    (tendsto_exp_atTop.comp h.late) (fun _ => exp_pos _) hA hL hB hP h₁ h₂
    (hd.mono (hw.trans subset_closure) (hy.trans subset_closure)) x hx

end UniqueCFT.FixedArmLimit
end
