module

public import UniqueCFT.Model.Loop.Fixed
public import UniqueCFT.Lattice.Curve.Average
public import UniqueCFT.Entropy.Curve.Inset

/-! The true lattice plane and its Wightman reconstruction give both
variational bounds for arbitrary separated bounded windows. A strictly
contractible conditioning region needs no enlargement at the limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Planar Entropy.Pulse Entropy.Sweep GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Real Metric

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a b t N : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R}

theorem GNS.curved_pairs (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    (hb : IsSubsequentialScalingLimit ν p b μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, b n = (N n)⁻¹)
    (hp : ∀ n, 0 < N n) :
    Curve.PairTransfer (planeEntropy ν) N (vacuum R) (planeNet (completedGround hμ hR).net) := by
  let D := canonical (ν := ν) hμ
  rw [reconstructed_plane hμ hR]
  apply (ContactTransfer.curved_pairs D hb hN ha hp).transport (Wick.orientedPlane hμ hR)
    (norm_vacuum _ _) (Wick.orientedPlane_vacuum hμ hR)
  intro A ho
  rw [physicalPlane_eq hμ hR D,Function.comp_apply,D.openNet_eq ho]

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem pairs :
    Curve.PairTransfer (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) :=
  GNS.curved_pairs hμ hR h.field (tendsto_exp_atTop.comp h.late)
    (.of_forall fun j => exp_neg (t j)) (fun _ => exp_pos _)

theorem upper_at {B V : Set ℂ} {c : ℂ} (hb : Window B)
    (ho : IsOpen V) (hv : Bornology.IsBounded V)
    (he : closure V = closure B)
    (ha : planeNet (completedGround hμ hR).net V = planeNet (completedGround hμ hR).net B)
    (hi : Curve.Inset V c) :
    Curve.UpperAt (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B := by
  obtain ⟨_,hs⟩ := h.scale
  exact h.pairs.upper_at (GNS.vacuum_information R).unit (GNS.completed_rigid hμ hR)
    (GNS.reconstructed_scale hμ hR hs) hb ho hv he ha hi

theorem upper_disk {c : ℂ} {r : ℝ} (hr : 0 < r) :
    Curve.UpperAt (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball c r) :=
  h.upper_at (window_ball c r) isOpen_ball isBounded_ball rfl rfl (Curve.Inset.disk hr)

end FixedArmLimit

end UniqueCFT
end
