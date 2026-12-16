module

public import UniqueCFT.Model.Loop.Increment
public import UniqueCFT.Model.Loop.CommonDual
public import UniqueCFT.Entropy.Curve.FarPair
public import UniqueCFT.Entropy.Pulse.Cap

/-! Recover the commutant when the tested region is added to a
mixed quantum and magnetic reading. The classical part of the
commutant remains the original record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra
open Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {P B T V : Set ℂ}

theorem mixed_outer_split (_hb : Region B) (hv : Region V) (hd : Disjoint B V) :
    planeNet (completedGround hμ hR).net (closure B)ᶜ =
      join (planeNet (completedGround hμ hR).net (closure (B ∪ V))ᶜ)
        (planeNet (completedGround hμ hR).net V) := by
  have hh : closure B ⊆ Vᶜ := closure_minimal (disjoint_left.mp hd) hv.isOpen.isClosed_compl
  have hi : V ⊆ (closure B)ᶜ := fun _ hz hw => hh hw hz
  rw [split_curve hμ hR isClosed_closure.isOpen_compl hv.isOpen hi hv.curve,
    closure_union,compl_union,Set.sdiff_eq,join_comm]

theorem mixed_outer_join (hb : Region B) (hv : Region V) (hd : Disjoint B V) (P : Set ℂ) :
    mixed hμ hR (closure B)ᶜ P = join (mixed hμ hR (closure (B ∪ V))ᶜ P)
      (planeNet (completedGround hμ hR).net V) := by
  rw [mixed,mixed,mixed_outer_split hμ hR hb hv hd,join_assoc,
    join_comm _ (diagonal hμ hR P),← join_assoc]

theorem promote_cap (hp : Region P) (hb : Region B) (hv : Region V)
    (hbp : Disjoint B P) (hpv : Disjoint P V) (hbv : Disjoint B V)
    (he : exactRecorded hμ hR B P) (he' : exactRecorded hμ hR (B ∪ V) P) :
    ClosedOver (mixed hμ hR B P) (planeNet (completedGround hμ hR).net V) ∧
    cap (mixed hμ hR B P) (planeNet (completedGround hμ hR).net V) =
      mixed hμ hR (closure (B ∪ P ∪ V))ᶜ P := by
  have hi := disjoint_union_left.mpr ⟨hbv,hpv⟩
  have heq := measured_exact hμ hR hb.isOpen hp.isOpen hb.curve hp.curve hbp he
  have ht := measured_exact hμ hR (hb.union hv).isOpen hp.isOpen (hb.union hv).curve hp.curve
    (disjoint_union_left.mpr ⟨hbp,hpv.symm⟩) he'
  rw [union_right_comm B V P] at ht
  constructor
  · have hd : Disjoint (closure (B ∪ P ∪ V))ᶜ V :=
      disjoint_left.mpr fun _ hz hx => hz (subset_closure (.inr hx))
    exact closedOver_of_rejoin (mixed_apart_probe hμ hR hp hbv hpv)
      (mixed_apart_probe hμ hR hp hd hpv) (by
        rw [heq,VonNeumannAlgebra.commutant_commutant,
          mixed_outer_join hμ hR (hb.union hp) hv hi])
  rw [cap,← mixed_union hμ hR hb.isOpen hv.isOpen,ht,VonNeumannAlgebra.commutant_commutant]

end UniqueCFT.GNS
end
