module

public import StressTensor.KernelGerm.Report

/-! The physical annular sensor controls a local event multiplied
by a distant, uniformly bounded spin test. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Mixing UniqueCFT.Entropy.Kosaki
open UniqueCFT.Coupling (localField localField_le law limit_law)
open UniqueCFT.Observation.Gaussian
open StressTensor.KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A T : ℕ → Finset Site} {U V : Set (Point 2)} {r : Realization ν p a μ}
    {k : ℕ → ℕ} {x y : Lp ℝ 2 μ.toMeasure} {s : Set TemperedField}
    {F B G : ℕ → SpinConfiguration → ℝ} {δ ε : ℝ}

theorem ProjectsTo.pair_bound (h : ProjectsTo r A k x y) (hf : Represents r A x F)
    (hb : EventAt r A k s B) (hs : MeasurableSet[localField V] s)
    (L : Sensor (mΞ := localField V) ν (r.spin ∘ k) (law μ) Prod.fst
      (A ∘ k) (T ∘ k) δ)
    (lg : ∀ n, SpinLocal (T n) (G n)) (hg : ∀ n τ, |G n τ| ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |∫ τ, F (k n) τ * B (k n) τ * G (k n) τ ∂ν.val.toMeasure| ≤
      δ + (‖(space μ V).starProjection y‖ + ε) := by
  let f n τ := F (k n) τ * B (k n) τ
  have lf (n : ℕ) : SpinLocal (A (k n)) (f n) := (hf.1 _).mul (hb.reads _)
  have bf (n : ℕ) (τ : SpinConfiguration) : |f n τ| ≤ 1 := by
    unfold f
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.2.1 _ _)).trans (hb.bound _ _)
  obtain ⟨κ, K, S, X, ls, mx₀, ht, hr⟩ := L
  let Y n := S n ∘ r.spin (k n)
  have ms (n : ℕ) : Measurable (Y n) :=
    (ls n).measurable.comp (r.measure _).measurable
  have mx : Measurable X := mx₀.mono
    ((MeasurableSpace.comap_mono (localField_le V)).trans (limit_law μ).measurable.comap_le)
    le_rfl
  have mp (n : ℕ) : Measurable (f n ∘ r.spin (k n)) :=
    (Reads.measurable (lf n)).comp (r.measure _).measurable
  have hh := likelihood_bound ms mx ht mp (fun n _ => bf n _)
    (bulkMap μ ((space μ V).starProjection y)) (h.report hf hb hs ms mx₀ ht) hε
  rw [LinearIsometry.norm_map] at hh
  filter_upwards [hr, hh] with n hn hn'
  have hg' : SpinLocal ((T ∘ k) n) (G (k n)) := lg _
  have he := hn.2.2.pairing hn.1 hn.2.1 (ls n) (lf n) hg' (bf n) (hg _)
  have eq (w : EuclideanSpace ℝ κ) :
      (∫ τ, f n τ * kernel (S n τ) w ∂ν.val.toMeasure) =
      ∫ ω, (f n ∘ r.spin (k n)) ω * kernel (Y n ω) w ∂law μ := by
    rw [← (r.measure (k n)).map_eq]
    exact integral_map (r.measure _).measurable.aemeasurable
      ((Reads.measurable (lf n)).mul ((continuous_shift_kernel w).measurable.comp
        (ls n).measurable)).aestronglyMeasurable
  simp_rw [eq] at he
  exact he.trans (add_le_add le_rfl hn')

theorem ProjectsTo.pair_limit (h : ProjectsTo r A k x y) (hf : Represents r A x F)
    (hb : EventAt r A k s B)
    (lg : ∀ n, SpinLocal (T n) (G n)) (hg : ∀ n τ, |G n τ| ≤ 1)
    {b : Lp ℝ 2 μ.toMeasure}
    (he : ∀ᵐ ω ∂law μ, Tendsto (fun n => B (k n) (r.spin (k n) ω) * G (k n) (r.spin (k n) ω))
      atTop (𝓝 (bulkMap μ b ω))) :
    Tendsto (fun n => ∫ τ, F (k n) τ * B (k n) τ * G (k n) τ ∂ν.val.toMeasure)
      atTop (𝓝 ⟪b, y⟫) := by
  let H (n : ℕ) (τ : SpinConfiguration) := B n τ * G n τ
  have hm (n : ℕ) : Measurable (H n) :=
    (Reads.measurable (hb.reads n)).mul (Reads.measurable (lg n))
  have hn (n : ℕ) (τ : SpinConfiguration) : |H n τ| ≤ 1 := by
    unfold H
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb.bound _ _)).trans (hg _ _)
  have ht := h.reading hf (H := fun n => H (k n) ∘ r.spin (k n))
    (fun n => (hm _).comp (r.measure _).measurable) (fun _ _ => hn _ _) he
  refine ht.congr fun n => ?_
  rw [← (r.measure (k n)).map_eq]
  simp only [mul_assoc]
  exact (integral_map (r.measure _).measurable.aemeasurable
    ((Reads.measurable (hf.1 (k n))).mul (hm (k n))).aestronglyMeasurable).symm

end StressTensor.KernelGerm
end
