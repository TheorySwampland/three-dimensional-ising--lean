module

public import UniqueCFT.Model.FiniteArm.Adjacent
public import UniqueCFT.Model.PhysicalIsolated
public import UniqueCFT.Entropy.Isolated.FiniteOrbit
public import UniqueCFT.Entropy.Isolated.FixedBound

/-! The lattice series controls the actual isolated window, all of
its geometric expansions and the decreasing sequence of thin windows.
The transfer is on the prescribed reconstruction of the same field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Entropy Entropy.Isolated Entropy.Pulse Entropy.Planar Geometry.Pulse
open Filter Set MeasureTheory Real GNS.Spectrum
open Coupling (globalGerm)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {φ : NormalizationTest} {t : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α p γ B D C r : ℝ}
    (h : PolygonMean ν α p γ B)
    (hμ : IsSubsequentialScalingLimit ν φ (fun i => exp (-(t i))) μ)
    (hR : IsWightmanReconstruction μ R) (ht : Tendsto t atTop atTop)
    (hc : Isolated.StripConstant ν C)
    (hα : 0 < α) (ha : α < 1/2) (hγ : 2*α < 1-γ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ i, baseReading ν α p (t i) ≤ D)

include h hμ ht hc hα ha hγ hB hD hb

theorem PolygonMean.record_windows (M : Records μ) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), Summable (fun n => windowFee ν t C n (4^n*r)) ∧
      ∀ j, FiniteBoundAt (vacuum globalGerm μ.toMeasure) M.net (windowFee ν t C) (4^j*r) j := by
  have ha' := h.adjacent hμ M ht hc hα hB hD hb
  filter_upwards [ae_cap_radii ha',h.window_radii hα ha hγ hB hD hc.1 hb] with r hr hf
  exact ⟨hf.2,finiteOrbit (norm_vacuum _ _) (M.local_of_limit (ν := ν) hμ)
    (M.rigid_of_limit (ν := ν) hμ) (Isolated.openLimit M hμ)
    (fun n => windowFee_nonneg hc.1 n _) (fun n => hr n n) hf.2⟩

include hR

theorem PolygonMean.physical_windows :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), Summable (fun n => windowFee ν t C n (4^n*r)) ∧
      ∀ j, FiniteBoundAt (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
        (windowFee ν t C) (4^j*r) j := by
  let M := canonical (ν := ν) hμ
  filter_upwards [h.record_windows hμ ht hc hα ha hγ hB hD hb M] with r hr
  refine ⟨hr.1,fun j => ?_⟩
  rw [GNS.reconstructed_plane]
  apply FiniteBoundAt.transport (hr.2 j) (Wick.orientedPlane hμ hR) (norm_vacuum _ _)
    (Wick.orientedPlane_vacuum hμ hR)
  intro U hU
  rw [GNS.physicalPlane_eq hμ hR M, Function.comp_apply, M.openNet_eq hU]

/-- The three geometrical uses of the finite-arm estimates on one net. -/
theorem PolygonMean.windows :
    let N := (completedGround hμ hR).net
    IsolatedCost (GNS.vacuum R) (planeNet N) ∧ ThinRange (GNS.vacuum R) (planeNet N) ∧
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      FixedBoundAt (GNS.vacuum R) (planeNet N) (windowCost ν t C (log r)) r := by
  have hw := h.physical_windows hμ hR ht hc hα ha hγ hB hD hb
  have hf := (h.window_series hα ha hγ hB hD hc.1 hb).2
  have he : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      FiniteBoundAt (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
        (windowFee ν t C) r 0 := by
    filter_upwards [hw] with r hr
    have hu : FiniteBoundAt (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
        (windowFee ν t C) (4^0*r) 0 := hr.2 0
    rw [pow_zero,one_mul] at hu
    exact @hu
  refine ⟨isolatedCost_of_finite he,thinRange_of_finite hw,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,he] with r hr hi
  exact hi.fixed (hf.nonneg _) (le_of_eq (by rw [windowCost_log (show 0 < r from hr)]; rfl))

end UniqueCFT.Selection.FiniteArm
end
