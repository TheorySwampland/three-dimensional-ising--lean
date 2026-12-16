module

public import UniqueCFT.Conformal.Transfer.ShiftProxy
public import UniqueCFT.Lattice.Strip.Window.Interior.Proxy
import UniqueCFT.Conformal.Spectrum.Limit

/-! Heat matrix elements of plane insertions reduce to field pairings.
The same representative tests every receiving vector strictly above
the observation ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Metric Entropy.Planar Coupling
open UniqueCFT.Transfer (proxyBall farAbove)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum GNS.Spectrum.Wick
open scoped InnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {t h : ℝ}

theorem inner_heat (ht : 0 ≤ t) (x b : GNS.space R) :
    ⟪x,(timeHeat R).T t b⟫_ℂ =
      ⟪receiving hμ hR t x,(identification hμ hR b).val⟫_ℂ := by
  have he : ⟪(timeHeat R).T t x,b⟫_ℂ = ⟪x,(timeHeat R).T t b⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) ht x b
  rw [← he, ← (identification hμ hR).inner_map_map, project hμ hR ht,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

theorem heat_pair (ht : 0 ≤ t) (x b : GNS.space R) :
    ⟪b,(timeHeat R).T t x⟫_ℂ =
      ⟪(identification hμ hR b).val,receiving hμ hR t x⟫_ℂ := by
  rw [← (identification hμ hR).inner_map_map, project hμ hR ht,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem heat_of_proxy {z : ℂ} (hh : 0 < h) (ht : 7*h < t)
    {b : GNS.space R} {w : Lp ℂ 2 μ.toMeasure}
    (he : ∀ y ∈ lpMeas ℂ ℂ (localField (farAbove z h)) 2 μ.toMeasure,
      ⟪w,y⟫_ℂ = ⟪(identification hμ hR b).val,y⟫_ℂ) (x : GNS.space R) :
    ⟪x,(timeHeat R).T t b⟫_ℂ = ⟪receiving hμ hR t x,w⟫_ℂ := by
  have hp : 0 ≤ t := le_trans (by positivity : 0 ≤ 7*h) ht.le
  rw [inner_heat hμ hR hp, ← inner_conj_symm, ← he _ (receiving_far hμ z hR hh ht x),
    inner_conj_symm]

theorem exists_heat_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {R : WightmanFamily 2}
        (r : UniqueCFT.Transfer.Realization ν p a μ) (hR : IsWightmanReconstruction μ R)
        (D : Records μ) (z : ℂ) {h : ℝ}, 0 < h →
      ∀ T ∈ D.net (ball z h),
      ∃ w ∈ lpMeas ℂ ℂ (localField (proxyBall z h)) 2 μ.toMeasure, ‖w‖ ≤ C * (‖T‖ + 1) ∧
        ∀ t : ℝ, 7*h < t → ∀ x : GNS.space R,
          ⟪x,(timeHeat R).T t ((identification r.limit hR).symm
            (T (vacuum globalGerm μ.toMeasure)))⟫_ℂ = ⟪receiving r.limit hR t x,w⟫_ℂ := by
  obtain ⟨C,hC,H⟩ := exists_complex_proxy ν
  refine ⟨C,hC,?_⟩
  intro p a μ R r hR D z h hh T hT
  obtain ⟨w,hw,hb,he⟩ := H r D z hh T hT
  refine ⟨w,hw,hb,fun t ht => heat_of_proxy r.limit hR (z := z) hh ht ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact he

end UniqueCFT.StripWindow.Interior
end
