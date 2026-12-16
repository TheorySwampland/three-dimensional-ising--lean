module

public import UniqueCFT.Entropy.Loop.ForceDisk
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The finite circular observation reads the difference of increments
on the two sides of the root, using the same window for both. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter
open scoped Topology

def read (S : Finset Site → ℝ) (A : Set Site) (W : Finset Site) : ℝ :=
  (increment S 0 (observed A W) - increment S 0 (observed Aᶜ W)) / 2

variable {S : Finset Site → ℝ} {M : ℝ} {A B : Set Site}

theorem read_antitone (hs : Submodular S) (h : A ⊆ B) (W : Finset Site) :
    read S B W ≤ read S A W := by
  have hp {C D : Set Site} (he : C ⊆ D) :=
    hs.increment_antitone (observed_mono he (Finset.Subset.refl W)) (observed_ne _ _)
  exact div_le_div_of_nonneg_right (sub_le_sub (hp h) (hp (compl_subset_compl.mpr h)))
    (by norm_num)

theorem read_bound (hb : SiteBound S M) (A : Set Site) (W : Finset Site) :
    |read S A W| ≤ M := by
  have hp (C : Set Site) : |increment S 0 (observed C W)| ≤ M := hb _ _
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hp A)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hp Aᶜ)
  unfold read
  exact abs_le.mpr ⟨by linarith only [h₁,h₄], by linarith only [h₂,h₃]⟩

variable {X : Type*} [MeasurableSpace X] {K : X → Set Site} {W : X → Finset Site}

theorem measurable_observed (h : ∀ i, MeasurableSet {x | i ∈ K x}) (hw : Measurable W) :
    Measurable (fun x => observed (K x) (W x)) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_observed]
  apply measurableSet_setOfPred.mp
  exact ((measurableSet_setOfPred.mpr (measurable_const (a := (i ≠ 0)))).inter
    (measurableSet_setOfPred.mpr (measurable_finset_iff.mp hw i))).inter (h i)

theorem measurable_read (S : Finset Site → ℝ) (h : ∀ i, MeasurableSet {x | i ∈ K x})
    (hw : Measurable W) : Measurable (fun x => read S (K x) (W x)) := by
  have hm := measurable_of_countable (increment S 0)
  exact ((hm.comp (measurable_observed h hw)).sub
    (hm.comp (measurable_observed (K := fun x => (K x)ᶜ) (fun i => (h i).compl) hw))).div_const _

abbrev Frame := ℂ × Circle

def frameLaw : Measure Frame := centerLaw.prod orientation

instance frameLaw_probability : IsProbabilityMeasure frameLaw :=
  inferInstanceAs (IsProbabilityMeasure (centerLaw.prod orientation))

def value (S : Finset Site → ℝ) (n : ℕ) (A : Set ℂ) (z : ℂ) (p : Frame) : ℝ :=
  read S (condition A z p.2) (circleWindow n p.1)

def sample (S : Finset Site → ℝ) (n : ℕ) (A : Set ℂ) (z : ℂ) : ℝ :=
  ∫ p, value S n A z p ∂frameLaw

variable {D : X → Set ℂ} {f : X → ℂ} {p : X → Frame}

theorem measurable_value (S : Finset Site → ℝ) (n : ℕ)
    (h : MeasurableSet {x : X × ℂ | x.2 ∈ D x.1}) (hf : Measurable f) (hp : Measurable p) :
    Measurable (fun x => value S n (D x) (f x) (p x)) := by
  refine measurable_read S ?_ ((measurable_circleWindow n).comp hp.fst)
  intro i
  have hu : Measurable (fun x => (x, f x + rotation (p x).2 (embed i))) := by
    simp only [rotation_apply]
    exact measurable_id'.prodMk (hf.add ((Circle.measurable_coe.comp hp.snd).mul_const _))
  exact hu h

theorem measurable_sample (S : Finset Site → ℝ) (n : ℕ)
    (h : MeasurableSet {x : X × ℂ | x.2 ∈ D x.1}) (hf : Measurable f) :
    Measurable (fun x => sample S n (D x) (f x)) := by
  have hu : Measurable (fun t : (X × Frame) × ℂ => (t.1.1, t.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hm := measurable_value S n (X := X × Frame) (D := fun p => D p.1)
    (f := fun p => f p.1) (p := Prod.snd) (hu h) (hf.comp measurable_fst) measurable_snd
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end UniqueCFT.Entropy.Sweep.TwoSided
end
