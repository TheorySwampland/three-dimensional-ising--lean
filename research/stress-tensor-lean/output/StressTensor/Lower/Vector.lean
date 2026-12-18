module

public import StressTensor.Lower.Magnetic
public import UniqueCFT.Conformal.Radial.Ball
public import UniqueCFT.Field.Coupling.RigidLaw
import UniqueCFT.Analysis.HarmonicProfile
import StressTensor.TwoPoint.Geometry

/-! A magnetic pair in the exterior L² space. Its rigid transforms are
still products of positive compact tests and have the same norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest}

namespace Magnetic

variable (h : Magnetic μ Δ)

include h in
theorem pair_memLp (f g : RealTest) :
    MemLp (fun ω : TemperedField => ω f * ω g) 2 μ.toMeasure := by
  have hc : Continuous (fun ω : TemperedField => ω f * ω g) :=
    (continuous_eval_const _).mul (continuous_eval_const _)
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simpa only [Fin.prod_univ_add (a := 2) (b := 2), Fin.append_left, Fin.append_right,
      sq, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    using h.products (2 + 2) (Fin.append ![f, g] ![f, g])

def vector (f g : RealTest) : Ambient μ := (h.pair_memLp f g).toLp _

theorem vector_ae (f g : RealTest) :
    h.vector f g =ᵐ[μ.toMeasure] fun ω => ω f * ω g := (h.pair_memLp f g).coeFn_toLp

theorem vector_pair (X : Ambient μ) (f g : RealTest) :
    ⟪X, h.vector f g⟫ = ∫ ω, X ω * (ω f * ω g) ∂μ.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.vector_ae f g] with ω hw
  rw [hw, Real.inner_apply]

theorem vector_sq (f g : RealTest) :
    ‖h.vector f g‖ ^ 2 = mixedMoment μ (Fin.append ![f,g] ![f,g]) := by
  rw [← real_inner_self_eq_norm_sq, h.vector_pair, mixedMoment]
  apply integral_congr_ae
  filter_upwards [h.vector_ae f g] with ω hw
  simp only [hw, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem vector_local {U : Set (Point 2)} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hg : HasCompactSupport (g : Point 2 → ℝ)) (hf' : tsupport (f : Point 2 → ℝ) ⊆ U)
    (hg' : tsupport (g : Point 2 → ℝ) ⊆ U) : h.vector f g ∈ localSpace μ U := by
  have ht : Measurable[localField U] (fun ω : TemperedField => ω f * ω g) :=
    (measurable_eval hf hf').mul (measurable_eval hg hg')
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (ht.stronglyMeasurable.aestronglyMeasurable.congr (h.vector_ae f g).symm)

theorem vector_pull (hμ : IsSubsequentialScalingLimit ν p a μ) (U : Rigid) (f g : RealTest) :
    ‖h.vector (U.pull f) (U.pull g)‖ = ‖h.vector f g‖ := by
  have he : h.vector (U.pull f) (U.pull g) =
      Lp.compMeasurePreserving U.sample (U.preserving hμ) (h.vector f g) := by
    apply Lp.ext
    refine (h.vector_ae _ _).trans ?_
    exact ((Lp.coeFn_compMeasurePreserving _ (U.preserving hμ)).trans
      ((U.preserving hμ).quasiMeasurePreserving.ae_eq_comp (h.vector_ae f g))).symm
  rw [he, Lp.norm_compMeasurePreserving]

end Magnetic

/-- Both tests are in the strict exterior, including their full closed
supports. They are nonnegative, compact and do not touch one another. -/
structure Exterior (R : ℝ) (f g : RealTest) : Prop where
  compact_f : HasCompactSupport (f : Point 2 → ℝ)
  compact_g : HasCompactSupport (g : Point 2 → ℝ)
  nonneg_f : ∀ x, 0 ≤ f x
  nonneg_g : ∀ x, 0 ≤ g x
  outside_f : tsupport (f : Point 2 → ℝ) ⊆ outside R
  outside_g : tsupport (g : Point 2 → ℝ) ⊆ outside R
  disjoint : Disjoint (tsupport (f : Point 2 → ℝ)) (tsupport (g : Point 2 → ℝ))

theorem Exterior.local (hg : Exterior R f g) (h : Magnetic μ Δ) :
    h.vector f g ∈ localSpace μ (outside R) :=
  h.vector_local hg.compact_f hg.compact_g hg.outside_f hg.outside_g

theorem pull_support (U : Rigid) (f : RealTest) :
    tsupport (U.pull f : Point 2 → ℝ) = U.motion ⁻¹' tsupport (f : Point 2 → ℝ) := by
  rw [show ⇑(U.pull f) = ⇑f ∘ ⇑U.motion from funext (U.pull_apply f), tsupport_comp_eq_preimage]

theorem Pair.pulled (h : Pair R f g) (hv : Velocity R v) (U : Rigid)
    (ha : U.shift ∈ tsupport (StressEnergyTensor.strain v)) :
    Exterior (2 * R) (U.pull f) (U.pull g) := by
  have hh (i : Fin 2) (y : Point 2) (hy : U.motion y ∈ tsupport (![f, g] i : Point 2 → ℝ)) :
      y ∈ outside (2 * R) := by
    have hd := (h.separated hv ha i _ hy).trans_le
      (norm_le_euclidean_radius (U.motion y - U.shift))
    rw [U.motion_apply, add_sub_cancel_right, TwoPoint.radius_mulVec U.orthogonal] at hd
    exact hd
  refine ⟨U.pull_compact h.left.compact, U.pull_compact h.right.compact, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => by rw [U.pull_apply]; exact h.left.nonneg _
  · exact fun x => by rw [U.pull_apply]; exact h.right.nonneg _
  · rw [pull_support]
    exact fun y hy => hh 0 y hy
  · rw [pull_support]
    exact fun y hy => hh 1 y hy
  rw [pull_support, pull_support, Set.disjoint_left]
  exact fun _ hy hz => h.apart hy hz rfl

end StressTensor.Lower
end
