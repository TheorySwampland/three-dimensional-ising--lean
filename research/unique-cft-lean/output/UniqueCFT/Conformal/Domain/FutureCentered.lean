module

public import UniqueCFT.Conformal.Diamond.Completed
public import UniqueCFT.Conformal.Diamond.MagneticConformal
public import UniqueCFT.Conformal.Spectrum.ScaleImage
import Mathlib.Tactic.Linarith

/-! The completed centered diamonds as a concrete family of local
algebras for the common-domain criterion. Their exhaustion and
displaced containment use only the actual net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum Filter
open Domain

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

/-- Only positive radii enter the geometric statements. -/
def centeredAlgebra (r : ℝ) : LocalAlgebra (GNS.vacuum R) :=
  let c := if 0 < r then r else 1
  let hc : 0 < c := by unfold c; split <;> first | assumption | exact one_pos
  let h := completed_standardAt hμ hR (-c) (mul_pos zero_lt_two hc)
  LocalAlgebra.ofCyclic _ h.1 h.2

theorem centeredAlgebra_eq {r : ℝ} (hr : 0 < r) :
    (centeredAlgebra hμ hR r).algebra = completed hμ hR (-r) (2*r) := by
  change completed hμ hR (-(if 0 < r then r else 1)) (2*(if 0 < r then r else 1)) = _
  rw [ite_eq_left hr]

theorem centered_contains {K : Set (Point 2)} (hk : IsCompact K) :
    ∀ᶠ r in atTop, K ⊆ region (-r) (2*r) := by
  have hs : Continuous speed := by unfold speed; fun_prop
  obtain ⟨b,hb⟩ := (hk.image hs).bddAbove
  obtain ⟨c,hc⟩ := (hk.image (hs.comp continuous_neg)).bddAbove
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop c] with r h₁ h₂
  intro x hx
  constructor
  · rw [neg_smul,sub_neg_eq_add]
    exact UniqueCFT.Magnetic.future_of_speed ((hb ⟨x,hx,rfl⟩).trans_lt h₁)
  · rw [show -r+2*r = r by ring,sub_eq_add_neg,add_comm]
    exact UniqueCFT.Magnetic.future_of_speed ((hc ⟨x,hx,rfl⟩).trans_lt h₂)

theorem centered_exhausts : Magnetic.Plane.Exhausts (centeredAlgebra hμ hR) := by
  intro f hf
  filter_upwards [centered_contains (K := tsupport (⇑f)) hf,eventually_gt_atTop (0:ℝ)]
    with r hi hr
  rw [centeredAlgebra_eq hμ hR hr]
  exact ⟨region (-r) (2*r),⟨hf,hi⟩,original_le_completed hμ hR _⟩

theorem centered_fits : FitsAtLarge (centeredAlgebra hμ hR) := by
  intro r hr
  filter_upwards [eventually_gt_atTop r] with c hc
  rw [centeredAlgebra_eq hμ hR hr,centeredAlgebra_eq hμ hR (hr.trans hc)]
  exact ⟨completed_fits hμ hR _ (by linarith only [hc]),completed_fits_dual hμ hR _ _ _⟩

theorem centered_magnetic :
    MagneticInput (timeHeat R) (Wick.magneticField hμ hR) (centeredAlgebra hμ hR) :=
  Wick.magneticInput_of_exhaustion hμ hR (centered_exhausts hμ hR)

theorem centered_local :
    LocalInput (timeHeat R) (Wick.magneticField hμ hR) (centeredAlgebra hμ hR) :=
  (centered_magnetic hμ hR).localInput (centered_fits hμ hR)

end UniqueCFT.Diamond.Future
end
