module

public import UniqueCFT.Lattice.Report.Null.Actual
public import UniqueCFT.Lattice.Report.Null.Criterion
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The invisible subspace is stable under each fixed translation.
Testing on exterior records costs at most the radius of the shift. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle)
open scoped Classical Topology

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure (Site → A)} {Q : Site → (Site → A) → Law A}
    {f : (Site → A) → ℝ} {a : A} {i : Site}

omit [Fintype A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shift_continuous (i : Site) : Continuous (shift (A := A) i) :=
  continuous_pi fun j => continuous_apply (i+j)

omit [Fintype A] in
theorem shift_mean (a : A) (hs : ∀ g : (Site → A) → ℝ, Continuous g →
    (∫ x, g (shift i x) ∂μ) = ∫ x, g x ∂μ)
    (hf : Continuous f) (O : Finset Site) (x : Site → A) :
    fixedMean μ O x (f ∘ shift i) =
      fixedMean μ (O.image (· - i)) (shift i x) f := by
  have : Nonempty A := ⟨a⟩
  let T := O.image (· - i)
  let u := (record T (shift i x)).indicator (fun _ => (1:ℝ))
  have hu : Continuous u := (record_reads T (shift i x)).continuous
  have he (y : Site → A) : u (shift i y) = (record O x).indicator (fun _ => (1:ℝ)) y := by
    have hh : shift i y ∈ record T (shift i x) ↔ y ∈ record O x := by
      constructor
      · intro h j hj
        simpa only [shift,add_sub_cancel] using h _ (Finset.mem_image_of_mem (· - i) hj)
      intro h j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      simpa only [shift,add_sub_cancel] using h k hk
    simp only [u,Set.indicator,hh]
  have h₁ := hs u hu
  have h₂ := hs _ (hu.mul hf)
  simp only [Pi.mul_apply,he] at h₁ h₂
  unfold u at h₁ h₂
  simp only [integral_indicator (measurable_record _ _),setIntegral_const,smul_eq_mul,mul_one] at h₁
  change (∫ y, (record O x).indicator (fun _ => (1:ℝ)) y * (f ∘ shift i) y ∂μ) = _ at h₂
  simp only [← Set.indicator_mul_left,one_mul,integral_indicator (measurable_record _ _)] at h₂
  exact congrArg₂ (· / ·) h₂ h₁

theorem Lawful.shift_invisible [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : Lawful μ Q a) (hf : f ∈ invisible Q a) (i : Site)
    (hs : ∀ g : (Site → A) → ℝ, Continuous g → (∫ x, g (shift i x) ∂μ) = ∫ x, g x ∂μ) :
    f ∘ shift i ∈ invisible Q a := by
  have hc := (Null.invisible_iff.mp hf).1
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let r := latticeRadius i
  refine (h.invisible_iff (hc.comp (shift_continuous i))).mpr fun d => ?_
  obtain ⟨C,hC,hc'⟩ := (h.invisible_iff hc).mp hf d
  refine ⟨(1+(r:ℝ))^d * (C+|B|),by positivity,fun k O hd x => ?_⟩
  rw [shift_mean a hs hc]
  rcases le_total k r with hk|hk
  · refine mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right
      (Nat.cast_le.mpr hk) _) _) ?_ (abs_nonneg _) (by positivity)
    refine fixedMean_bound fun y _ => ?_
    rw [←Real.norm_eq_abs]
    exact (hB y (Set.mem_univ _)).trans ((le_abs_self B).trans (le_add_of_nonneg_left hC))
  have ht : Disjoint (O.image (· - i)) (box (k-r)) := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.disjoint_left.mp hd hq
    have hu := radius_triangle q i 0
    rw [sub_zero,sub_zero] at hu
    have hw := mem_box_iff_latticeRadius_le.mp hj'
    apply mem_box_iff_latticeRadius_le.mpr
    unfold r at *
    omega
  have hu : 1+(k:ℝ) ≤ (1+(r:ℝ)) * (1+((k-r:ℕ):ℝ)) := by
    have he : (k:ℝ) = r + ((k-r:ℕ):ℝ) := by exact_mod_cast (Nat.add_sub_of_le hk).symm
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (k-r:ℕ))]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu d)
    (abs_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hc' _ _ ht _).trans (le_add_of_nonneg_right
    (abs_nonneg _))) (by positivity)

end UniqueCFT.Report.Null
end
