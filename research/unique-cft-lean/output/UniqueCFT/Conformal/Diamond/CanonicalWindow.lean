module

public import UniqueCFT.Conformal.Diamond.GeneratorDomain
public import UniqueCFT.Conformal.Diamond.GNSWindow

/-! The canonical small window of a scale covariant field. All ordinary
spacetime quantities are evaluated on the physical unitary groups.
Only the local modular generators are left as input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

theorem pushScale_compact {h : ℝ} (hh : 0 < h) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (pushScale h f : Point 2 → ℝ) := by
  refine (hf.comp_smul (inv_pos.mpr hh).ne').mono' ?_
  intro x hx
  by_contra hn
  apply hx
  rw [pushScale_apply hh, image_eq_zero_of_notMem_tsupport hn, mul_zero]

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (p : Profile) (K : ℝ → Point 2 → Point 2 → GNS.space R)

/-- Compact probability profile of width h. -/
def standardWindow (h : ℝ) : Window (GNS.space R) :=
  let f := pushScale h p.test
  let x := GNS.one R f
  gnsWindow R f (K h) (Complex.I • Domain.energy (scaleGroup hR hs) x)
    (fun j => Complex.I • Domain.energy (boostGroup R j) x)

/-- The profile and its ordinary motion derivatives are all realized
by the reconstructed field, independently of its modular action. -/
theorem standardWindow_profileOrbit :
    ProfileOrbit R p (standardWindow hR hs p K) Δ := by
  refine ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ _ => rfl, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hd := Domain.hasDerivAt_energy (scaleGroup hR hs)
      (scale_mem hR hs (pushScale_compact hh p.compact))
    simp_rw [scaleGroup_one] at hd
    exact hd
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    intro j
    exact Domain.hasDerivAt_energy (boostGroup R j) (boost_mem R j (pushScale_compact hh p.compact))

end UniqueCFT.Diamond
end
