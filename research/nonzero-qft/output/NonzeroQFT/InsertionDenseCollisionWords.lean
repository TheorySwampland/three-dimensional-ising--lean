module

public import NonzeroQFT.InsertionOSSpace
public import NonzeroQFT.JointMeasure

import Mathlib.Algebra.Star.BigOperators

/-! Joint-measure pairings of finite sums of words of one fixed length. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory Set OsterwalderSchraderAxiom
open scoped InnerProductSpace

variable {μ : FieldLaw} {m : FieldMirror} {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The reflected first half of the configuration in the OS pairing. -/
def denseLeft (m : FieldMirror) {n : ℕ} (x : Config 2 (n + n)) : Config 2 n :=
  fun j => m.reflect (x (j.castAdd n))

/-- The second half of the configuration in the OS pairing. -/
def denseRight {n : ℕ} (x : Config 2 (n + n)) : Config 2 n :=
  fun j => x (j.natAdd n)

/-- The configuration-space coefficient of a finite sum of words. -/
def denseCoefficient (f : ι → Fin n → Probe m) (c : ι → ℂ) (x : Config 2 n) : ℂ :=
  ∑ i, c i * ∏ j, ((f i j).val (x j) : ℂ)

/-- The OS vector of a finite sum of words with labels in `Fin n`. -/
def denseVector (D : Datum μ m) (f : ι → Fin n → Probe m) (c : ι → ℂ) : State D :=
  ∑ i, c i • word D (List.ofFn (f i))

theorem continuous_denseLeft (m : FieldMirror) (n : ℕ) :
    Continuous (denseLeft m (n := n)) :=
  continuous_pi fun j => m.reflect.continuous.comp (continuous_apply (j.castAdd n))

theorem continuous_denseRight (n : ℕ) : Continuous (denseRight (n := n)) :=
  continuous_pi fun j => continuous_apply (j.natAdd n)

theorem continuous_denseCoefficient (f : ι → Fin n → Probe m) (c : ι → ℂ) :
    Continuous (denseCoefficient f c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul <|
    continuous_finsetProd _ fun j _ =>
      Complex.continuous_ofReal.comp ((f i j).val.continuous.comp (continuous_apply j))

private theorem hasCompactSupport_product {r : ℕ} (f : Fin r → RealTest)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ)) :
    HasCompactSupport (fun z : Config 2 r => ∏ i, f i (z i)) := by
  apply HasCompactSupport.intro'
    (isCompact_univ_pi (fun i => hf i)) (isClosed_set_pi (fun _ _ => isClosed_closure))
  intro z hz
  by_contra hP
  apply hz
  intro i _
  apply subset_tsupport
  exact fun hi => hP (Finset.prod_eq_zero (Finset.mem_univ i) hi)

private def densePairTest (f g : Fin n → Probe m) : Fin (n + n) → RealTest :=
  Fin.append (fun j => m.reflectTest (f j).val) (fun j => (g j).val)

private theorem hasCompactSupport_densePairTest (f g : Fin n → Probe m) (k : Fin (n + n)) :
    HasCompactSupport (densePairTest f g k : Point 2 → ℝ) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [densePairTest, Fin.append_left]
    exact (f i).property.1.comp_homeomorph m.reflect.toHomeomorph
  · simpa only [densePairTest, Fin.append_right] using (g j).property.1

private def densePairTensor (f g : Fin n → Probe m) (x : Config 2 (n + n)) : ℂ :=
  (∏ i, densePairTest f g i (x i) : ℝ)

private theorem hasCompactSupport_densePairTensor (f g : Fin n → Probe m) :
    HasCompactSupport (densePairTensor f g) :=
  (hasCompactSupport_product _ (hasCompactSupport_densePairTest f g)).comp_left Complex.ofReal_zero

private theorem densePairTensor_eq (f g : Fin n → Probe m) (x : Config 2 (n + n)) :
    densePairTensor f g x =
      ((∏ j, (f j).val (denseLeft m x j) : ℝ) : ℂ) *
        ((∏ j, (g j).val (denseRight x j) : ℝ) : ℂ) := by
  simp only [densePairTensor, densePairTest, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, FieldMirror.reflectTest_apply,
    denseLeft, denseRight, Complex.ofReal_mul]

private theorem integrable_densePairTensor (ρ : Measure (Config 2 (n + n)))
    [IsFiniteMeasureOnCompacts ρ] (f g : Fin n → Probe m) :
    Integrable (densePairTensor f g) ρ :=
  (Complex.continuous_ofReal.comp <| continuous_finsetProd _ fun i _ =>
    (densePairTest f g i).continuous.comp (continuous_apply i)).integrable_of_hasCompactSupport
      (hasCompactSupport_densePairTensor f g)

private theorem denseCoefficient_pair_eq_sum (f : ι → Fin n → Probe m) (c : ι → ℂ)
    (g : κ → Fin n → Probe m) (d : κ → ℂ) (x : Config 2 (n + n)) :
    star (denseCoefficient f c (denseLeft m x)) * denseCoefficient g d (denseRight x) =
      ∑ i, ∑ j, (star (c i) * d j) * densePairTensor (f i) (g j) x := by
  simp only [denseCoefficient, star_sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) fun i _ => ?_
  refine Finset.sum_congr (rfl : (Finset.univ : Finset κ) = _) fun j _ => ?_
  simp only [densePairTensor_eq, Complex.ofReal_prod, star_mul, star_prod, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- The joint-measure pairing of two finite sums of words is integrable. -/
theorem integrable_denseCoefficient_pair (ρ : Measure (Config 2 (n + n)))
    [IsFiniteMeasureOnCompacts ρ] (f : ι → Fin n → Probe m) (c : ι → ℂ)
    (g : κ → Fin n → Probe m) (d : κ → ℂ) :
    Integrable (fun x => star (denseCoefficient f c (denseLeft m x)) *
      denseCoefficient g d (denseRight x)) ρ := by
  simp only [denseCoefficient_pair_eq_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_densePairTensor ρ (f i) (g j)).const_mul _

private theorem kernel_ofFn (f g : Fin n → Probe m) :
    kernel μ m (List.ofFn f) (List.ofFn g) = (mixedMoment μ (densePairTest f g) : ℂ) := by
  simp only [kernel, mixedMoment, densePairTest, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, List.get_eq_getElem, List.getElem_ofFn]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  congr 1
  · exact Equiv.prod_comp (finCongr (List.length_ofFn (f := f)))
      (fun i => ω (m.reflectTest (f i).val))
  · exact Equiv.prod_comp (finCongr (List.length_ofFn (f := g))) (fun i => ω (g i).val)

private theorem kernel_eq_integral_densePairTensor {M : MomentDistribution}
    {ρ : Measure (Config 2 (n + n))} (hρ : RepresentsJointMeasure M (n + n) ρ)
    (hM : RepresentsFieldMoments μ M) (f g : Fin n → Probe m) :
    kernel μ m (List.ofFn f) (List.ofFn g) = ∫ x, densePairTensor f g x ∂ρ := by
  obtain ⟨_, T, hT, hMT⟩ := hM (n + n) (densePairTest f g)
  have heq : (T : Config 2 (n + n) → ℂ) = densePairTensor f g := funext hT
  have hTc : HasCompactSupport (T : Config 2 (n + n) → ℂ) := by
    rw [heq]
    exact hasCompactSupport_densePairTensor f g
  rw [kernel_ofFn, ← hMT, (hρ.2 T hTc).2, heq]

/-- The OS inner product of two sums of equally long words is the integral of their
configuration-space coefficients, with reflection and conjugation on the left. -/
theorem inner_denseVector_eq_integral (D : Datum μ m) {M : MomentDistribution}
    {ρ : Measure (Config 2 (n + n))} (hρ : RepresentsJointMeasure M (n + n) ρ)
    (hM : RepresentsFieldMoments μ M) (f : ι → Fin n → Probe m) (c : ι → ℂ)
    (g : κ → Fin n → Probe m) (d : κ → ℂ) :
    ⟪denseVector D f c, denseVector D g d⟫_ℂ =
      ∫ x, star (denseCoefficient f c (denseLeft m x)) *
        denseCoefficient g d (denseRight x) ∂ρ := by
  let : ρ.Regular := hρ.1
  have hint (i : ι) (j : κ) :
      Integrable (fun x => (star (c i) * d j) * densePairTensor (f i) (g j) x) ρ :=
    (integrable_densePairTensor ρ (f i) (g j)).const_mul _
  rw [denseVector, denseVector, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right,
    starRingEnd_apply, inner_word, denseCoefficient_pair_eq_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset κ) = _) fun j _ => ?_
  rw [integral_const_mul, kernel_eq_integral_densePairTensor hρ hM]
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
