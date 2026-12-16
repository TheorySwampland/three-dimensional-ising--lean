module

public import UniqueCFT.Field.Ordered.Joint
import Mathlib.Tactic.Ring

/-! The ordinary L² inner product of two bulk polynomials is a joint
configuration integral. No reflection is used in this identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ComplexConjugate ComplexInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {n : ℕ}

def monomial (hμ : IsSubsequentialScalingLimit ν p a μ) (f : Fin n → RealTest) :
    Lp ℂ 2 μ.toMeasure :=
  (Complex.ofRealCLM.comp_memLp' (field_product_memLp hμ f)).toLp _

theorem monomial_ae (hμ : IsSubsequentialScalingLimit ν p a μ) (f : Fin n → RealTest) :
    monomial hμ f =ᵐ[μ.toMeasure] fun ω => (∏ i, ω (f i) : ℝ) :=
  (Complex.ofRealCLM.comp_memLp' (field_product_memLp hμ f)).coeFn_toLp

theorem monomial_inner (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f g : Fin n → RealTest) :
    ⟪monomial hμ f, monomial hμ g⟫ = (mixedMoment μ (Fin.append f g) : ℂ) := by
  rw [L2.inner_def, mixedMoment, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [monomial_ae hμ f, monomial_ae hμ g] with ω hf hg
  rw [hf, hg, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Complex.ofReal_mul]

def left (x : Config 2 (n + n)) : Config 2 n := fun i => x (i.castAdd n)
def right (x : Config 2 (n + n)) : Config 2 n := fun i => x (i.natAdd n)

theorem tensor_append (f g : Fin n → RealTest) (x : Config 2 (n + n)) :
    tensor (Fin.append f g) x = conj (tensor f (left x)) * tensor g (right x) := by
  simp only [tensor, Fin.prod_univ_add, Fin.append_left, Fin.append_right, left, right,
    Complex.conj_ofReal, Complex.ofReal_mul]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def coefficient (f : ι → Fin n → RealTest) (c : ι → ℂ) (x : Config 2 n) : ℂ :=
  ∑ i, c i * tensor (f i) x

def combination (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : ι → Fin n → RealTest) (c : ι → ℂ) : Lp ℂ 2 μ.toMeasure :=
  ∑ i, c i • monomial hμ (f i)

theorem coefficient_pair (f : ι → Fin n → RealTest) (c : ι → ℂ)
    (g : κ → Fin n → RealTest) (d : κ → ℂ) (x : Config 2 (n + n)) :
    conj (coefficient f c (left x)) * coefficient g d (right x) =
      ∑ i, ∑ j, (conj (c i) * d j) * tensor (Fin.append (f i) (g j)) x := by
  simp only [coefficient, map_sum, map_mul, tensor_append]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset ι) = _) fun i _ => ?_
  refine Finset.sum_congr (rfl : (Finset.univ : Finset κ) = _) fun j _ => ?_
  ring

theorem Joint.gram (D : Joint μ (n + n)) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : ι → Fin n → RealTest) (c : ι → ℂ)
    (g : κ → Fin n → RealTest) (d : κ → ℂ)
    (hf : ∀ i j, HasCompactSupport (⇑(f i j))) (hg : ∀ i j, HasCompactSupport (⇑(g i j))) :
    Integrable (fun x => conj (coefficient f c (left x)) * coefficient g d (right x)) D.law ∧
    ⟪combination hμ f c, combination hμ g d⟫ =
      D.factor * ∫ x, conj (coefficient f c (left x)) * coefficient g d (right x) ∂D.law := by
  have hc (i : ι) (j : κ) (k : Fin (n + n)) :
      HasCompactSupport (⇑(Fin.append (f i) (g j) k)) := by
    induction k using Fin.addCases with
    | left k => rw [Fin.append_left]; exact hf _ _
    | right k => rw [Fin.append_right]; exact hg _ _
  have ht (i : ι) (j : κ) := D.pair (Fin.append (f i) (g j)) (hc i j)
  have hi (i : ι) (j : κ) := (ht i j).1.const_mul (conj (c i) * d j)
  simp only [coefficient_pair]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    Finset.mul_sum, combination, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum, combination, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, monomial_inner, (ht i j).2, integral_const_mul]
  ring

end UniqueCFT.OrderedTest
end
