module

public import UniqueCFT.Conformal.Diamond.CommonDomain
public import UniqueCFT.Conformal.Diamond.TransportAlgebra

/-! The finite modular samples in the common-domain argument are the
generators of actual translated local algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)}

/-- Nine translates of a single local algebra. -/
def sampleAlgebra (A : Domain.LocalAlgebra (GNS.vacuum R)) (i : Fin 9) :
    Domain.LocalAlgebra (GNS.vacuum R) :=
  translateAlgebra A (-(Reading.sample i))

namespace CommonDomain

variable (d : CommonDomain hR hs (fun s => (N s).action))

theorem centered_derivative {s : ℝ} (hs₀ : 0 < s) (hL : d.L < 2*s) (x : Point 2) (ξ : d.D) :
    HasDerivAt (fun t => (translateAlgebra (N s) (-x)).action.V t ξ.val)
      (centered (d.values ξ).K s (-x)) 0 := by
  have hd := ((GNS.translation R (-x)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (d.local_derivative s hs₀ hL x ξ)
  have he (v : GNS.space R) : (GNS.translation R (-x)).restrictScalars ℝ (GNS.translation R x v) = v := by
    change GNS.translation R (-x) (GNS.translation R x v) = v
    rw [← ContinuousLinearMap.comp_apply, ← GNS.translation_add, neg_add_cancel,
      GNS.translation_zero, one_apply_eq_self]
  simp only [Function.comp_def, he] at hd
  simp only [translateAlgebra_action, neg_neg]
  exact hd

theorem centered_eq_skew {s : ℝ} (hs₀ : 0 < s) (hL : d.L < 2*s) (x : Point 2) (ξ : d.D) :
    centered (d.values ξ).K s (-x) = (translateAlgebra (N s) (-x)).action.J ξ.val :=
  (d.centered_derivative hs₀ hL x ξ).deriv.symm

theorem approximates_of_samples {p : Profile} {c : ℝ} (hc : 0 < c) (hL : d.L < 2*c)
    {ξ : ℕ → d.D} (ht : Tendsto (fun n => (ξ n).val) atTop (𝓝 (GNS.one R p.test)))
    (hg : ∀ i : Fin 9, CauchySeq (fun n => (sampleAlgebra (N c) i).action.J (ξ n).val)) :
    d.Approximates p := by
  refine ⟨c, ξ, hc, hL, ht, fun i => ?_⟩
  simp_rw [d.centered_eq_skew hc hL]
  exact hg i

end CommonDomain
end UniqueCFT.Diamond
end
