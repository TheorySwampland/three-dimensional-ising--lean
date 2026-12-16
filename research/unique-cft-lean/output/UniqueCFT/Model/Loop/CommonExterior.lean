module

public import UniqueCFT.Model.Loop.Common
public import UniqueCFT.Model.Loop.ExteriorRead
public import UniqueCFT.Model.Loop.Admit
public import UniqueCFT.Lattice.Curve.Window

/-! The bounded classical transfer determines the unbounded exterior
by truncation. The actual exterior spin reading is the difference of
two bounded quantum entropies with different sets of pins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Narrow Real Set Metric Filter

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P X T : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem exterior_transfer (hp : Curve.Region P) (hx : Curve.Region X) (ht : Curve.Region T)
    (hd : Disjoint P (T ∪ X)) (hg : Disjoint T X)
    (hs : Disjoint (closure T) (closure (closure (P ∪ T ∪ X))ᶜ))
    (he : Curve.Gate.ExteriorDual (planeNet (completedGround hμ hR).net)
      (GNS.diagonal hμ hR) P X T) :
    Curve.Converges (fun n => Curve.exteriorRead (Pinned.regionProfile (planeLaw ν))
      (exp (t n)) P X T)
      (chargeAt (GNS.vacuum R) (GNS.diagonal hμ hR P)
        (join (GNS.diagonal hμ hR P) (GNS.diagonal hμ hR T))
        (planeNet (completedGround hμ hR).net (closure (P ∪ T ∪ X))ᶜ)) := by
  have hu := (hp.union ht).union hx
  refine GNS.exteriorRead_converges hμ hR (tendsto_exp_atTop.comp h.late)
    hp.window hx.window ht.window hd hg hp.isOpen ht.isOpen hp.curve ht.curve hu.curve ?_
  filter_upwards [he] with j hj
  have hb : Curve.Region (ball (0:ℂ) (j:ℝ)) := ⟨isOpen_ball,isBounded_ball,
    (CurveCover.sphere _ _).mono frontier_ball_subset_sphere⟩
  have ha := hb.remove hu
  have hpa : Disjoint P (ball 0 (j:ℝ) \ closure (P ∪ T ∪ X)) :=
    disjoint_left.mpr fun _ hp ha => ha.2 (subset_closure (.inl (.inl hp)))
  have hta := hs.symm.mono_left (closure_mono (show
    ball 0 (j:ℝ) \ closure (P ∪ T ∪ X) ⊆ (closure (P ∪ T ∪ X))ᶜ from fun _ h => h.2))
  exact h.classical_transfer (hp.windows ha ht hpa (hd.mono_right subset_union_left)
    (hta.mono subset_closure subset_closure)) hp.curve ha.curve ht.curve hta hj

end UniqueCFT.FixedArmLimit
end
