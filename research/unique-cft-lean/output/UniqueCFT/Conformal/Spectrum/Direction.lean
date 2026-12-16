module

public import UniqueCFT.Conformal.Spectrum.Vacuum
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Closedness of the Stone graph and real linearity in the direction
of translation on the common generator domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Filter Set Complex Diamond.Domain
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E)

theorem closed_energy {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → E} {x y : E}
    (hmem : ∀ᶠ i in l, f i ∈ U.generatorDomain)
    (hx : Tendsto f l (𝓝 x)) (hy : Tendsto (fun i => energy U (f i)) l (𝓝 y)) :
    x ∈ U.generatorDomain ∧ energy U x = y := by
  have hu : TendstoUniformly (fun i t => I • U.U t (energy U (f i)))
      (fun t => I • U.U t y) l := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hy ε hε] with i hi
    intro t
    rwa [dist_comm, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul, norm_I, one_mul,
      norm_group, ← dist_eq_norm]
  have hd := hasDerivAt_of_tendstoUniformly (f := fun i t => U.U t (f i))
    (g := fun t => U.U t x) hu (hmem.mono fun i hi => hasDerivAt_energy_at U hi)
    (fun t => ((U.U t).continuous.tendsto x).comp hx) 0
  rw [U.zero, one_apply_eq_self] at hd
  exact energy_derivative_eq U hd

theorem tendsto_orbit_apply {f : ℝ → E} {x : E} (hf : Tendsto f (𝓝[≠] 0) (𝓝 x)) :
    Tendsto (fun t => U.U t (f t)) (𝓝[≠] 0) (𝓝 x) := by
  have h₁ : Tendsto (fun t => U.U t (f t - x)) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_group]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hf
  have h₂ := ((U.continuous x).tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  simpa only [map_sub, sub_add_cancel, U.zero, one_apply_eq_self, zero_add] using h₁.add h₂

variable {d : ℕ} [NeZero d] (R : WightmanFamily d) {a b : Point d} {x : space R}

theorem add_direction (ha : x ∈ (timeGroup R a).generatorDomain)
    (hb : x ∈ (timeGroup R b).generatorDomain) :
    x ∈ (timeGroup R (a+b)).generatorDomain ∧
      energy (timeGroup R (a+b)) x = energy (timeGroup R a) x + energy (timeGroup R b) x := by
  apply energy_derivative_eq
  rw [hasDerivAt_iff_tendsto_slope_zero, smul_add, add_comm (I • _)]
  have ha' := (hasDerivAt_energy (timeGroup R a) ha).tendsto_slope_zero
  have hb' := (hasDerivAt_energy (timeGroup R b) hb).tendsto_slope_zero
  refine ((tendsto_orbit_apply (timeGroup R a) hb').add ha').congr fun t => ?_
  simp only [zero_add, (timeGroup R a).zero, (timeGroup R b).zero,
    (timeGroup R (a+b)).zero, one_apply_eq_self, timeGroup_apply, smul_add, translation_add,
    ContinuousLinearMap.comp_apply]
  change (translation R (t • a)).restrictScalars ℝ
      (t⁻¹ • (translation R (t • b) x - x)) + _ = _
  rw [map_smul, map_sub, ← smul_add]
  simp

theorem smul_direction (ha : x ∈ (timeGroup R a).generatorDomain) (r : ℝ) :
    x ∈ (timeGroup R (r • a)).generatorDomain ∧
      energy (timeGroup R (r • a)) x = r • energy (timeGroup R a) x := by
  apply energy_derivative_eq
  have h := hasDerivAt_energy (timeGroup R a) ha
  have hh : HasDerivAt (fun t => (timeGroup R a).U t x)
      (I • energy (timeGroup R a) x) ((0 : ℝ)*r) := by simpa using h
  have hc := hh.scomp (h := fun t => t*r) 0 ((hasDerivAt_id' (0 : ℝ)).mul_const r)
  simpa only [Function.comp_def, one_mul, timeGroup_apply, smul_smul, smul_comm r I] using hc

end UniqueCFT.GNS.Spectrum
end
