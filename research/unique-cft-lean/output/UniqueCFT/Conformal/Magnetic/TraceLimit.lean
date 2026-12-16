module

public import UniqueCFT.Conformal.Magnetic.TraceAverage
public import UniqueCFT.Conformal.Domain.TraceLimit
public import UniqueCFT.Lattice.PlaneTrace.Uniform

/-! The one-sided spatial trace before dilation symmetry is known.
The estimate relative to the current magnetic scale works at every
radius. A weaker absolute bound gives the regularity required by the
operator construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

theorem cauchy_of_inner_pairs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : ℕ → V} {c : ℝ}
    (h : Tendsto (fun i : ℕ × ℕ => ⟪v i.1,v i.2⟫_ℝ) atTop (𝓝 c)) : CauchySeq v := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have he := h.comp tendsto_atTop_diagonal
  have h₁ := he.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have h₂ := he.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  rw [prod_atTop_atTop_eq] at h₁ h₂
  have hx := ((h₁.add h₂).sub (h.const_mul 2)).sqrt
  rw [← two_mul, sub_self, Real.sqrt_zero] at hx
  refine hx.congr (fun i => ?_)
  change Real.sqrt (⟪v i.1,v i.1⟫_ℝ + ⟪v i.2,v i.2⟫_ℝ - 2 * ⟪v i.1,v i.2⟫_ℝ) =
    dist (v i.1) (v i.2)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, add_sub_right_comm,
    ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

namespace Profile

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K)

include hK

theorem converges_radial (u : trials) :
    Tendsto (fun n => vector hμ (P.test u n)) atTop (𝓝 (P.limit hμ u)) := by
  apply tendsto_nhds_limUnder
  exact cauchySeq_tendsto_of_complete (cauchy_of_inner_pairs (P.pair_limit_radial hμ hK u))

omit hK in
private theorem norm_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : ℕ → V} {x : V} {c : ℝ} (hv : Tendsto v atTop (𝓝 x))
    (hp : Tendsto (fun i : ℕ × ℕ => ⟪v i.1,v i.2⟫_ℝ) atTop (𝓝 c)) : ‖x‖^2 = c := by
  rw [← real_inner_self_eq_norm_sq]
  exact tendsto_nhds_unique (hv.inner (𝕜 := ℝ) hv) (hp.comp tendsto_atTop_diagonal)

theorem norm_radial (u : trials) :
    ‖P.limit hμ u‖^2 = ∫ z, radialPairing K u z 0 :=
  norm_pair (P.converges_radial hμ hK u) (P.pair_limit_radial hμ hK u)

theorem local_bound_radial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : trials} {p : Place} {r B : ℝ}, Placed u p r B →
      ‖P.limit hμ u‖ ≤ C * B * r^2 * Real.sqrt (radial K r) := by
  obtain ⟨D,hD,hd⟩ := exists_radial_control hμ hK
  obtain ⟨C,hC,he⟩ := radial_majorant_estimate hμ hK D
  refine ⟨C,hC,?_⟩
  intro u p r B hu
  have hB := (abs_nonneg _).trans (hu.bounded 0)
  have hr := hu.pos
  have hc : 0 ≤ traceCost K r :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (radial_nonneg hμ hK hr)
  apply le_of_sq_le_sq _ (by positivity)
  rw [P.norm_radial hμ hK]
  obtain ⟨hi,hb⟩ := he p r B hr
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hi ?_).trans hb))
  exact spatial_ae.mono fun _ hz => hu.radial_bound hd hD hc hz 0

theorem absolute_bound_radial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : trials} {p : Place} {r B : ℝ}, Placed u p r B → r ≤ 1 →
      ‖P.limit hμ u‖ ≤ C * B * r^(2-(3/4 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := P.local_bound_radial hμ hK
  obtain ⟨D,hD,hd⟩ := PlaneTrace.radial_bound hμ hK
  refine ⟨C * Real.sqrt D, by positivity, ?_⟩
  intro u p r B hu hr
  have hB := (abs_nonneg _).trans (hu.bounded 0)
  have hp := hu.pos
  have hs := Real.sqrt_le_sqrt ((le_div_iff₀ (PlaneTrace.weight_pos hp)).mp (hd r hp hr))
  rw [Real.sqrt_mul (radial_nonneg hμ hK hp), PlaneTrace.weight,
    Real.sqrt_eq_rpow (r^(3/2 : ℝ)), ← Real.rpow_mul hp.le,
    show (3/2 : ℝ) * (1/2) = 3/4 by norm_num] at hs
  have he : r ^ 2 = r^(2-(3/4 : ℝ)) * r^(3/4 : ℝ) := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_two]
  refine (h hu).trans ?_
  rw [he]
  exact (by ring : C * B * (r ^ (2 - (3/4:ℝ)) * r ^ (3/4:ℝ)) * Real.sqrt (radial K r) =
    C * B * r^(2-(3/4:ℝ)) * (Real.sqrt (radial K r) * r^(3/4:ℝ))).le.trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))

def regular_radial : Regular P hμ where
  exponent := 3/4
  subcritical := by norm_num
  converges := P.converges_radial hμ hK
  local_bound := P.absolute_bound_radial hμ hK

end Profile
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
