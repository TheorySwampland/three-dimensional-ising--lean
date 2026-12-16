module

public import UniqueCFT.Conformal.Domain.WordSmooth
public import UniqueCFT.Conformal.Domain.Mollify
public import UniqueCFT.Field.Spectrum.Gram
public import UniqueCFT.Entropy.WordDouble
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The real Schwartz word span is a core for every translation
generator. Test an annihilator of the word graph against a smoothed
vector. At fixed width this is a continuous functional of the input.
Removing the width gives the claim on the full generator domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open MeasureTheory Filter Diamond.Domain Entropy.PulseWord.Algebra
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {e : Point 2} {a b : space R}

private theorem orbit_preserves {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : OneParameterUnitaryGroup E) (s : ℝ) : PreservesTime U (U.U s) := by
  intro t x
  rw [← ContinuousLinearMap.comp_apply, ← U.add, add_comm, U.add,
    ContinuousLinearMap.comp_apply]

private theorem smoothed_annihilator
    (hz : ∀ u : List RealTest,
      ⟪a,vector R u⟫_ℂ + ⟪b,energy (timeGroup R e) (vector R u)⟫_ℂ = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {r : ℝ} (hr : 0 < r) (x : space R) :
    ⟪a,window (timeGroup R e) f r x⟫_ℂ +
      ⟪b,energy (timeGroup R e) (window (timeGroup R e) f r x)⟫_ℂ = 0 := by
  let U := timeGroup R e
  let H := Complex.I⁻¹ • ((-r⁻¹) • smearing U hf.continuous_deriv_one hc.deriv r)
  let L : space R →L[ℂ] ℂ :=
    (innerSL ℂ a).comp (smearing U hf.continuous hc r) + (innerSL ℂ b).comp H
  have he (y : space R) : L y =
      ⟪a,window U f r y⟫_ℂ + ⟪b,energy U (window U f r y)⟫_ℂ := by
    rw [energy_window U hf hc hr.ne']
    rfl
  rw [← he]
  refine (Wick.total_words R).induction (isClosed_eq L.continuous continuous_const) (fun u => ?_)
    (map_zero L) (fun _ _ h₁ h₂ => by rw [map_add,h₁,h₂,add_zero])
    (fun _ _ h => by rw [map_smul,h,smul_zero]) x
  let y := vector R u
  have hy : y ∈ U.generatorDomain := vector_mem_generatorDomain R e u
  rw [he, energy_smearing U hf.continuous hc r hy]
  have h₁ := integrable_window U hf.continuous hc r y
  have h₂ := integrable_window U hf.continuous hc r (energy U y)
  rw [window, window, ← integral_inner h₁, ← integral_inner h₂,
    ← integral_add (h₁.const_inner a) (h₂.const_inner b)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← ((orbit_preserves U (r*s)).preserves_energy hy).2, ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_right, inner_smul_right, ← mul_add]
  change _ * (⟪a,(timeGroup R e).U (r*s) (vector R u)⟫_ℂ +
    ⟪b,energy U ((timeGroup R e).U (r*s) (vector R u))⟫_ℂ) = 0
  rw [timeGroup_vector, hz, mul_zero]

theorem energy_annihilator
    (hz : ∀ u : List RealTest,
      ⟪a,vector R u⟫_ℂ + ⟪b,energy (timeGroup R e) (vector R u)⟫_ℂ = 0)
    {x : space R} (hx : x ∈ (timeGroup R e).generatorDomain) :
    ⟪a,x⟫_ℂ + ⟪b,energy (timeGroup R e) x⟫_ℂ = 0 := by
  let β : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f := β.normed volume
  have hf : ContDiff ℝ 1 f := β.contDiff_normed
  have hc : HasCompactSupport f := β.hasCompactSupport_normed
  have hi : ∫ t, f t = 1 := β.integral_normed
  have h₁ := window_tendsto (timeGroup R e) hf.continuous hc hi x
  have h₂ := energy_window_tendsto (timeGroup R e) hf.continuous hc hi hx
  refine tendsto_nhds_unique
    (((tendsto_const_nhds (x := a)).inner h₁).add ((tendsto_const_nhds (x := b)).inner h₂)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (smoothed_annihilator hz hf hc hr x).symm

def energyPairs (R : WightmanFamily 2) (e : Point 2) :=
  Submodule.span ℂ (Set.range fun u : List RealTest =>
    Double.pair (vector R u) (energy (timeGroup R e) (vector R u)))

theorem energy_core {x : space R} (hx : x ∈ (timeGroup R e).generatorDomain) :
    Double.pair x (energy (timeGroup R e) x) ∈ (energyPairs R e).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  exact energy_annihilator (a := v.fst) (b := v.snd) (fun u =>
    (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span ⟨u,rfl⟩)) hx

end UniqueCFT.GNS.Spectrum.Edge
end
