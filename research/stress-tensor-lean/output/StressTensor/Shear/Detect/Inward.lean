module

public import StressTensor.Lower.Vector
public import StressTensor.Shear.Exterior
public import UniqueCFT.Conformal.Radial.FactorMotion

/-!
The Ward measurement uses two separated magnetic tests outside the unit
sphere.  Kelvin inversion fixes the entire sphere space and turns these
into interior tests.  Positivity and disjointness survive the inversion.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {f g : RealTest} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (hm : Lower.Magnetic μ Δ)

structure Interior (f g : RealTest) : Prop where
  compact_f : HasCompactSupport (f : Point 2 → ℝ)
  compact_g : HasCompactSupport (g : Point 2 → ℝ)
  nonneg_f : ∀ x, 0 ≤ f x
  nonneg_g : ∀ x, 0 ≤ g x
  inside_f : tsupport (f : Point 2 → ℝ) ⊆ inside 1
  inside_g : tsupport (g : Point 2 → ℝ) ⊆ inside 1
  disjoint : Disjoint (tsupport (f : Point 2 → ℝ)) (tsupport (g : Point 2 → ℝ))

theorem outer_good (hc : HasCompactSupport (f : Point 2 → ℝ))
    (hs : tsupport (f : Point 2 → ℝ) ⊆ outside 1) : Kelvin.Good f := by
  refine ⟨hc,fun h => ?_⟩
  have hh : 1 < radius (0 : Point 2) := hs h
  norm_num [radius_is_norm] at hh

theorem inverted_inside (Δ : ℝ) (hf : Kelvin.Good f)
    (hs : tsupport (f : Point 2 → ℝ) ⊆ outside 1) :
    tsupport ⇑(Kelvin.test Δ f hf) ⊆ inside 1 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Kelvin.test_support Δ f hf hx
  change radius (Kelvin.inv y) < 1
  rw [Kelvin.radius_inv (hf.nonzero hy)]
  exact inv_lt_one_of_one_lt₀ (hs hy)

theorem inverted_nonneg (Δ : ℝ) (hf : Kelvin.Good f) (h : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ Kelvin.test Δ f hf x := fun _ =>
  mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (h _)

theorem inverted_interior (Δ : ℝ) (he : Lower.Exterior 1 f g)
    (hf : Kelvin.Good f) (hg : Kelvin.Good g) :
    Interior (Kelvin.test Δ f hf) (Kelvin.test Δ g hg) := by
  refine ⟨(Kelvin.test_good Δ f hf).1,(Kelvin.test_good Δ g hg).1,
    inverted_nonneg Δ hf he.nonneg_f,inverted_nonneg Δ hg he.nonneg_g,
    inverted_inside Δ hf he.outside_f,inverted_inside Δ hg he.outside_g,?_⟩
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨y,hy',hyx⟩ := Kelvin.test_support Δ f hf hx
  obtain ⟨z,hz',hzx⟩ := Kelvin.test_support Δ g hg hy
  have heq := Kelvin.inv_bijective.injective (hyx.trans hzx.symm)
  exact Set.disjoint_left.mp he.disjoint hy' (heq.symm ▸ hz')

theorem inverted_vector {φ : TemperedField ≃ᵐ TemperedField}
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) (hr : Kelvin.Reads μ Δ φ)
    (hf : Kelvin.Good f) (hg : Kelvin.Good g) :
    pull hp (hm.vector f g) =
      hm.vector (Kelvin.test Δ f hf) (Kelvin.test Δ g hg) := by
  apply Lp.ext
  refine ((pull_ae hp _).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (hm.vector_ae f g))).trans ?_
  refine Filter.EventuallyEq.trans ?_ (hm.vector_ae _ _).symm
  filter_upwards [hr f hf,hr g hg] with ω h₁ h₂
  exact congrArg₂ (· * ·) h₁ h₂

include hμ hcf in
theorem inward {u : Space μ} (he : Lower.Exterior 1 f g)
    (hn : ⟪u.val,hm.vector f g⟫ ≠ 0) :
    ∃ f g : RealTest, Interior f g ∧ ⟪u.val,hm.vector f g⟫ ≠ 0 := by
  have hf := outer_good he.compact_f he.outside_f
  have hg := outer_good he.compact_g he.outside_g
  obtain ⟨φ,_,hp,hr⟩ := Kelvin.sample hμ hcf
  refine ⟨_,_,inverted_interior Δ he hf hg,?_⟩
  rw [← (pull hp).inner_map_map,pull_fixed hμ hp hr,inverted_vector hm hp hr hf hg] at hn
  exact hn

include hμ in
theorem sphere_reading {w : Ambient μ} (hw : w ∈ localSpace μ (inside 1))
    (he : Lower.Exterior 1 f g) :
    ⟪(shell hcf.1 1 w).val,hm.vector f g⟫ = ⟪w,hm.vector f g⟫ := by
  have ht := predict_inner w (he.local hm)
  rw [predict_eq hμ hcf one_pos hw,Real.log_one,neg_zero,move_zero] at ht
  exact ht

end StressTensor.Shear.Detect
