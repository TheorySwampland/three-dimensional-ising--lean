module

public import UniqueCFT.Conformal.Diamond.AlgebraScale
public import UniqueCFT.Conformal.Diamond.BoundedWord
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Module

/-! A compact probability profile in any prescribed positive-radius
region. Localization is first proved at large radius and then transported
by a physical dilation of the actual GNS vacuum vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter MeasureTheory UniqueCFT.Modular
open scoped Topology

/-- One fixed choice of a positive smooth probability density. -/
def Profile.bump : Profile :=
  let b : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
  ⟨(b.hasCompactSupport_normed (μ := volume)).toSchwartzMap b.contDiff_normed,
    b.nonneg_normed, b.integral_normed, b.hasCompactSupport_normed⟩

def Profile.rescale (p : Profile) {h : ℝ} (hh : 0 < h) : Profile where
  test := pushScale h p.test
  nonnegative x := by
    rw [pushScale_apply hh]
    exact mul_nonneg (by positivity) (p.nonnegative _)
  mass := by
    simpa only [smul_eq_mul, mul_one, p.mass] using integral_pushScale hh p.test (fun _ => (1 : ℝ))
  compact := pushScale_compact hh p.compact

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {S : Domain.Heat (GNS.timeGroup R time)}
    {F : RealTest → GNS.space R → GNS.space R}
    {N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)}

theorem MagneticInput.local_one (h : MagneticInput S F N) (p : Profile) :
    ∀ᶠ r in atTop, GNS.one R p.test ∈ localSpace (N r).algebra (GNS.vacuum R) := by
  have hc : ∀ f ∈ [p.test], HasCompactSupport (f : Point 2 → ℝ) := by
    simpa using p.compact
  filter_upwards [h.boundedWord [p.test] hc] with r hr
  obtain ⟨A, ha, ht, ht'⟩ := hr
  have hv := (ht.add ht').const_smul (1/2 : ℝ)
  change Tendsto _ _ (𝓝 ((1/2 : ℝ) • (GNS.one R p.test + GNS.one R p.test))) at hv
  rw [show (1/2 : ℝ) • (GNS.one R p.test + GNS.one R p.test) = GNS.one R p.test by module] at hv
  exact (localSpace (N r).algebra (GNS.vacuum R)).isClosed.mem_of_tendsto hv
    (Eventually.of_forall fun j => (localSpace (N r).algebra (GNS.vacuum R)).smul_mem
      (1/2 : ℝ) (split_vacuum (ha j) _).1)

theorem AlgebraScale.local_changeWidth (ha : AlgebraScale hR hs N)
    {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {x : GNS.space R}
    (hx : x ∈ localSpace (N r).algebra (GNS.vacuum R)) :
    changeWidth hR hs h x ∈ localSpace (N (r*h)).algebra (GNS.vacuum R) := by
  have ht := (localSpace_covariant (dilationUnitary hR hs h) (N r).algebra (GNS.vacuum R) x).mp hx
  rw [ha r h hr hh, dilationUnitary_vacuum] at ht
  exact (localSpace (N (r*h)).algebra (GNS.vacuum R)).smul_mem (h ^ (-Δ)) ht

theorem MagneticInput.local_profile (h : MagneticInput S F N) (ha : AlgebraScale hR hs N)
    {r : ℝ} (hr : 0 < r) :
    ∃ p : Profile, GNS.one R p.test ∈ localSpace (N r).algebra (GNS.vacuum R) := by
  obtain ⟨s, hp, hs₀⟩ := ((h.local_one Profile.bump).and (eventually_gt_atTop (0 : ℝ))).exists
  have hh := div_pos hr hs₀
  refine ⟨Profile.bump.rescale hh, ?_⟩
  have hm := ha.local_changeWidth hs₀ hh hp
  rw [changeWidth_one hR hs hh, mul_div_cancel₀ _ hs₀.ne'] at hm
  exact hm

end UniqueCFT.Diamond
end
