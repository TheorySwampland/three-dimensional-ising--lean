module

public import UniqueCFT.Conformal.Domain.TraceAverage

/-! Strong convergence of one-sided layers in the Euclidean field law,
with the spatial covariance formula and a local cell estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane.Profile

open MeasureTheory Filter Set QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)

/-- The vector is chosen in the original probability space. -/
def limit (P : Profile) (hμ : IsSubsequentialScalingLimit ν q a μ)
    (u : trials) : Lp ℝ 2 μ.toMeasure :=
  limUnder atTop (fun n => vector hμ (P.test u n))

include hs hK

theorem converges (u : trials) :
    Tendsto (fun n => vector hμ (P.test u n)) atTop (𝓝 (P.limit hμ u)) := by
  let v (n : ℕ) := vector hμ (P.test u n)
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have h := P.pair_limit hμ hs hK u
  have he := h.comp tendsto_atTop_diagonal
  have h₁ := he.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have h₂ := he.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  rw [prod_atTop_atTop_eq] at h₁ h₂
  have hx := ((h₁.add h₂).sub (h.const_mul 2)).sqrt
  rw [← two_mul, sub_self, Real.sqrt_zero] at hx
  refine hx.congr (fun i => ?_)
  change Real.sqrt (⟪v i.1,v i.1⟫_ℝ + ⟪v i.2,v i.2⟫_ℝ - 2 * ⟪v i.1,v i.2⟫_ℝ) =
    dist (v i.1) (v i.2)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, add_sub_right_comm, ← norm_sub_sq_real,
    Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

omit hs hK in
private theorem norm_of_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : ℕ → V} {x : V} {c : ℝ} (h : Tendsto v atTop (𝓝 x))
    (hp : Tendsto (fun i : ℕ × ℕ => ⟪v i.1,v i.2⟫_ℝ) atTop (𝓝 c)) : ‖x‖^2 = c := by
  rw [← real_inner_self_eq_norm_sq]
  exact tendsto_nhds_unique (h.inner (𝕜 := ℝ) h) (hp.comp tendsto_atTop_diagonal)

theorem norm_formula (u : trials) :
    ‖P.limit hμ u‖^2 = ∫ z, pairing Δ (radial K 1) u z 0 :=
  norm_of_pair (P.converges hμ hs hK u) (P.pair_limit hμ hs hK u)

theorem local_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : trials} {p : Place} {r B : ℝ}, Placed u p r B →
      ‖P.limit hμ u‖ ≤ C * B * r^(2-Δ) := by
  obtain ⟨hlo,hhi⟩ := TwoPoint.dimension_bounds hμ hs hK
  have hl : 0 ≤ Δ := by linarith
  obtain ⟨C,hC,he⟩ := majorant_estimate hl (show Δ < 1 by linarith) (radial K 1)
  refine ⟨C,hC,?_⟩
  intro u p r B hu
  have hB := (abs_nonneg _).trans (hu.bounded 0)
  have hr := hu.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [P.norm_formula hμ hs hK]
  obtain ⟨hi,hb⟩ := he p r B hr
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hi ?_).trans hb))
  exact spatial_ae.mono fun _ hz => placed_bound hu hl hz 0

omit hs hK

/-- The two consequences of the covariance formula used by the
operator construction. A uniform local power majorant suffices even
when the covariance is not itself a power. -/
structure Regular (P : Profile) (hμ : IsSubsequentialScalingLimit ν q a μ) where
  exponent : ℝ
  subcritical : exponent < 1
  converges : ∀ u : trials,
    Tendsto (fun n => vector hμ (P.test u n)) atTop (𝓝 (P.limit hμ u))
  local_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : trials} {p : Place} {r B : ℝ},
    Placed u p r B → r ≤ 1 → ‖P.limit hμ u‖ ≤ C * B * r^(2-exponent)

def regular : Regular P hμ where
  exponent := Δ
  subcritical := (TwoPoint.dimension_bounds hμ hs hK).2.trans (by norm_num)
  converges := P.converges hμ hs hK
  local_bound := by
    obtain ⟨C,hC,h⟩ := P.local_bound hμ hs hK
    exact ⟨C,hC,fun hu _ => h hu⟩

namespace Regular

variable {P hμ} (D : Regular P hμ)
include D

theorem limit_add (u v : trials) :
    P.limit hμ (u + v) = P.limit hμ u + P.limit hμ v := by
  refine tendsto_nhds_unique_of_eventuallyEq (D.converges _)
    ((D.converges u).add (D.converges v)) (Eventually.of_forall fun n => ?_)
  have he : P.test (u+v) n = P.test u n + P.test v n := by
    ext x
    simp only [test_apply,Submodule.coe_add,Pi.add_apply,add_apply,mul_add]
  dsimp only
  rw [he]
  apply Lp.ext
  filter_upwards [vector_ae hμ (P.test u n + P.test v n), vector_ae hμ (P.test u n),
    vector_ae hμ (P.test v n), Lp.coeFn_add (vector hμ (P.test u n)) (vector hμ (P.test v n))]
    with z hsum h₁ h₂ h₃
  rw [h₃,Pi.add_apply,h₁,h₂,hsum,map_add]

theorem limit_smul (c : ℝ) (u : trials) :
    P.limit hμ (c • u) = c • P.limit hμ u := by
  refine tendsto_nhds_unique_of_eventuallyEq (D.converges _)
    ((D.converges u).const_smul c) (Eventually.of_forall fun n => ?_)
  have he : P.test (c • u) n = c • P.test u n := by
    ext x
    simp only [test_apply,Submodule.coe_smul,Pi.smul_apply,smul_apply,smul_eq_mul]
    ring
  dsimp only
  rw [he]
  apply Lp.ext
  filter_upwards [vector_ae hμ (c • P.test u n), vector_ae hμ (P.test u n),
    Lp.coeFn_smul c (vector hμ (P.test u n))] with z h₁ h₂ h₃
  rw [h₃,Pi.smul_apply,h₂,h₁,map_smul]

end Regular
end UniqueCFT.Diamond.Domain.Magnetic.Plane.Profile
end
