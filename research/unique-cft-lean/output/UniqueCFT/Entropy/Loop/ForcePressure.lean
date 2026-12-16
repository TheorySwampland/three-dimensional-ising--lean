module

public import UniqueCFT.Entropy.Loop.ForceRoot
public import Mathlib.MeasureTheory.Integral.Prod

/-! Symmetric pressure on unbounded planar regions. Parameter measurability
requires only Borel membership for the family of moving regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter

def condition (A : Set ℂ) (z : ℂ) (a : Circle) : Set Site :=
  {i | z + rotation a (embed i) ∈ A}

def pressure (S : Finset Site → ℝ) (A : Set ℂ) (z : ℂ) : ℝ :=
  ∫ a, score S (condition A z a) ∂orientation

variable {S : Finset Site → ℝ} {M : ℝ} {A B : Set ℂ}

theorem measurable_pressure {X : Type*} [MeasurableSpace X] (S : Finset Site → ℝ)
    {K : X → Set ℂ} (h : MeasurableSet {p : X × ℂ | p.2 ∈ K p.1})
    {f : X → ℂ} (hf : Measurable f) :
    Measurable (fun x => pressure S (K x) (f x)) := by
  have hm : Measurable (fun p : X × Circle => score S (condition (K p.1) (f p.1) p.2)) := by
    apply measurable_score
    intro i
    have hu : Measurable (fun p : X × Circle => (p.1, f p.1 + rotation p.2 (embed i))) := by
      simp only [rotation_apply]
      exact measurable_fst.prodMk ((hf.comp measurable_fst).add
        ((Circle.measurable_coe.comp measurable_snd).mul_const _))
    exact hu h
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem integrable_score (hb : SiteBound S M) (ha : MeasurableSet A) (z : ℂ) :
    Integrable (fun a => score S (condition A z a)) orientation := by
  have hm : Measurable (fun a => score S (condition A z a)) := by
    apply measurable_score
    intro i
    have hu : Measurable (fun a : Circle => z + rotation a (embed i)) := by
      simp only [rotation_apply]
      exact measurable_const.add (Circle.measurable_coe.mul_const _)
    exact hu ha
  exact Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs]
    exact score_bound hb _)

theorem pressure_bound (hb : SiteBound S M) (A : Set ℂ) (z : ℂ) :
    |pressure S A z| ≤ M := by
  have hi := norm_integral_le_of_norm_le (μ := orientation)
    (f := fun a => score S (condition A z a)) (integrable_const M)
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact score_bound hb _)
  rwa [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hi

theorem pressure_antitone (hs : Submodular S) (hb : SiteBound S M)
    (ha : MeasurableSet A) (hb' : MeasurableSet B) (h : A ⊆ B) (z : ℂ) :
    pressure S B z ≤ pressure S A z :=
  integral_mono (integrable_score hb hb' z) (integrable_score hb ha z)
    fun _ => score_antitone hs hb (fun _ hi => h hi)

@[simp] theorem pressure_compl (S : Finset Site → ℝ) (A : Set ℂ) (z : ℂ) :
    pressure S Aᶜ z = -pressure S A z := by
  have he (a : Circle) : condition Aᶜ z a = (condition A z a)ᶜ := rfl
  simp only [pressure, he, score_compl, integral_neg]

end UniqueCFT.Entropy.Sweep.TwoSided
end
