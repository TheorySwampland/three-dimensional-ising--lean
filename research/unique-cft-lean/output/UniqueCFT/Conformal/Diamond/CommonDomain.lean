module

public import UniqueCFT.Conformal.Diamond.SingleProfile
public import UniqueCFT.Conformal.Diamond.SamplingGraph
public import UniqueCFT.Conformal.Diamond.Vertical
public import UniqueCFT.Conformal.Diamond.GeneratorClosure

/-! Common-domain input before passing to a field vector. All directions
of the modular identities are tested only through real diagonal
expectations. The graph approximation below involves nine translates
of one and the same region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- The common domain for cap, height and wedge comparisons. The
real-time derivatives fix the normalizations and signs of the readings. -/
structure CommonDomain (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (M : ℝ → ModularAction (GNS.space R)) where
  D : Submodule ℂ (GNS.space R)
  dense : Dense (D : Set (GNS.space R))
  r : Reading (symmetricPart D)
  L : ℝ
  U : Set (Point 2)
  open_time : U ∈ 𝓝 time
  caps : AxisCaps U L r.K expectation
  heights : ∀ x i, HeightReading U r.K r.D r.P x (expectation i)
  wedge : WeakWedgeLimit r.K r.B expectation
  dilation : ∀ ξ : D, HasDerivAt (fun t => (scaleGroup hR hs).U t ξ.val) (skewValue ξ r.D) 0
  lorentz : ∀ (ξ : D) (j : Fin 2),
    HasDerivAt (fun t => (boostGroup R j).U t ξ.val) (skewValue ξ (r.B j)) 0
  translation : ∀ (ξ : D) (v : Point 2),
    HasDerivAt (fun t => (GNS.timeGroup R v).U t ξ.val) (skewValue ξ (r.P v)) 0
  local_derivative : ∀ S : ℝ, 0 < S → L < 2*S → ∀ (x : Point 2) (ξ : D),
    HasDerivAt (fun t => (M S).V t (GNS.translation R x ξ.val))
      (GNS.translation R x (skewValue ξ (centered r.K S (-x)))) 0

variable {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {M : ℝ → ModularAction (GNS.space R)}

namespace CommonDomain

variable (d : CommonDomain hR hs M)

/-- Pointwise values of the common-domain readings on a vector. -/
def values (ξ : d.D) : Reading (GNS.space R) := d.r.map (skewValue ξ)

theorem pullback (ξ : d.D) : (d.values ξ).Pullback d.L :=
  pullback_of_expectations d.dense d.open_time d.caps d.heights d.wedge ξ

/-- Sufficient graph approximation for a single fixed-width field test. -/
def Approximates (p : Profile) : Prop :=
  ∃ (c : ℝ) (ξ : ℕ → d.D), 0 < c ∧ d.L < 2*c ∧
    Tendsto (fun n => (ξ n).val) atTop (𝓝 (GNS.one R p.test)) ∧
    ∀ i : Fin 9, CauchySeq (fun n => centered (d.values (ξ n)).K c (-(Reading.sample i)))

/-- Once the nine modular graph components converge, every ordinary
generator converges to the derivative of the actual Wightman orbit. -/
theorem ordinary_limits {p : Profile} {c : ℝ} {ξ : ℕ → d.D}
    (ht : Tendsto (fun n => (ξ n).val) atTop (𝓝 (GNS.one R p.test)))
    (hc : Reading.Sampled (fun n => d.values (ξ n)) d.L c) :
    let w := unitReading hR hs p (fun _ _ => 0)
    Tendsto (fun n => (d.values (ξ n)).D) atTop (𝓝 w.D) ∧
    (∀ j, Tendsto (fun n => (d.values (ξ n)).B j) atTop (𝓝 (w.B j))) ∧
    ∀ v, Tendsto (fun n => (d.values (ξ n)).P v) atTop (𝓝 (w.P v)) := by
  refine ⟨tendsto_skew (scaleGroup hR hs) ht hc.dilation (fun n => d.dilation (ξ n))
    (Domain.hasDerivAt_energy _ (scale_mem hR hs p.compact)), fun j => ?_, fun v => ?_⟩
  · exact tendsto_skew (boostGroup R j) ht (hc.lorentz j) (fun n => d.lorentz (ξ n) j)
      (Domain.hasDerivAt_energy _ (boost_mem R j p.compact))
  · exact tendsto_skew (GNS.timeGroup R v) ht (hc.translation v)
      (fun n => d.translation (ξ n) v) (GNS.hasDerivAt_one_zero R p.test v)

end CommonDomain

end UniqueCFT.Diamond
end
