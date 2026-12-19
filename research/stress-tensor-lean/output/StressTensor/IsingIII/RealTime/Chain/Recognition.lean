module

public import StressTensor.IsingIII.RealTime.Chain.Trace.Smear
public import StressTensor.IsingIII.RealTime.Test
public import StressTensor.IsingIII.RealTime.Band.Core
public import UniqueCFT.Field.GNS.Test

/-! The reconstructed magnetic operator inserts the original Wightman
letter. The comparison starts on the positive heat range, passes to the
smooth domain and then removes compact support in the Schwartz topology. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped Topology SchwartzMap

variable {R : WightmanFamily 2}

/-- Strong convergence on smooth input vectors, including all output
energy powers. -/
theorem field_heat_limit (P : PointMatrix R) (f : 𝓢(Point 2, ℂ)) {x : GNS.space R}
    (hx : Smooth R x) (k : ℕ) :
    Tendsto (fun t => (Band.shift (evolution R))^[k] (P.field f ((timeHeat R).T t x)))
      (𝓝[>] 0) (𝓝 ((Band.shift (evolution R))^[k] (P.field f x))) := by
  have hlim := tendsto_iff_norm_sub_tendsto_zero.mp
    (Band.heat_power_tendsto (spectrum R) hx (k+3))
  have hh := hlim.const_mul (P.constant k * Oscillation.testSize (k+5) f)
  rw [mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hy : Smooth R ((timeHeat R).T t x) := smooth_heat (spectrum R) ht x
  have hd : Smooth R ((timeHeat R).T t x - x) := (domain R).sub_mem hy hx
  have he : P.field f ((timeHeat R).T t x - x) = P.field f ((timeHeat R).T t x) - P.field f x :=
    congrArg Subtype.val (map_sub (P.action f) (⟨_, hy⟩ : domain R) (⟨_, hx⟩ : domain R))
  have hb := P.loss f hd k
  rw [he, graphNorm, Band.power_sub (P.smooth f hy) (P.smooth f hx),
    graphNorm, Band.power_sub hy hx] at hb
  exact hb

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {p : NormalizationTest} (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)

theorem magneticMatrix_hermitian : (magneticMatrix h ha M).Hermitian :=
  fun y => magneticBlock_hermitian h ha M y

theorem magnetic_prepend {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (v : List RealTest) :
    magneticField h ha M (complexify f) (GNS.vector R v) = GNS.vector R (f :: v) := by
  let c : ℂ := Joint.probeScale μ p
  let x := M.J.symm (GNS.vector M.S v)
  have hv : Smooth R (GNS.vector R v) := GNS.vector_smooth R Diamond.time v
  have hx : Smooth R x := by
    rw [show x = _ from M.word_symm v]
    exact (domain R).smul_mem _ hv
  let D := Wick.traceProfile (tangent h p ha)
  have hu := Wick.word_boundary (tangent h p ha) M.reconstruction
    (D.estimate M.reconstruction) D.trace hf v
  have he : M.J (magneticField h ha M (complexify f) x) = c • GNS.vector M.S (f :: v) := by
    have hl := field_heat_limit (magneticMatrix h ha M) (complexify f) hx 0
    refine tendsto_nhds_unique_of_eventuallyEq
      ((M.J.continuous.tendsto _).comp hl) (hu.const_smul c) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with t (ht : 0 < t) (ht' : t < 1)
    change M.J (magneticField h ha M (complexify f) ((timeHeat R).T t x)) = _
    rw [magnetic_damped h ha M hf ⟨ht, ht'.le⟩, show M.J x = _ from M.J.apply_symm_apply _]
  have hback := congrArg M.J.symm he
  rw [LinearIsometryEquiv.symm_apply_apply, map_smul, M.word_symm, List.length_cons,
    pow_succ', smul_smul, show c = (Joint.probeScale μ p : ℂ) from rfl, mul_inv_cancel_left₀ M.nonzero] at hback
  unfold x at hback
  rw [M.word_symm, magneticField, PointMatrix.field_smul _ _ _ hv] at hback
  exact (smul_right_injective _ (pow_ne_zero _ (inv_ne_zero M.nonzero))) hback

/-- Every real Schwartz test acts by prepending that very letter, on
every word of the original magnetic family with no support conditions. -/
theorem magnetic_word (f : RealTest) (v : List RealTest) :
    magneticField h ha M (complexify f) (GNS.vector R v) = GNS.vector R (f :: v) := by
  have hv : Smooth R (GNS.vector R v) := GNS.vector_smooth R Diamond.time v
  have hc := ((magneticMatrix h ha M).test_continuous hv).comp complexify.continuous
  exact congrFun (Continuous.ext_on SchwartzMap.dense_hasCompactSupport hc
    (GNS.continuous_vector_cons R v) (fun _ hf => magnetic_prepend h ha M hf v)) f

theorem magnetic_moment (f : RealTest) (u v : List RealTest) :
    ⟪GNS.vector R u, magneticField h ha M (complexify f) (GNS.vector R v)⟫_ℂ =
      GNS.moment R.W (u.reverse ++ (f :: v)) := by
  rw [magnetic_word, GNS.inner_vector]

end StressTensor.IsingIII.RealTime.Chain
end
