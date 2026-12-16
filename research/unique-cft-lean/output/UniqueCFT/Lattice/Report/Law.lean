module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite reports with a strictly positive probability for each output.
Conditional probabilities are given by actual normalized weights. No
choice of a version on a zero-probability observation is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

/-- A full-support probability law on a finite alphabet. -/
@[ext] structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  positive : ∀ a, 0 < mass a
  total : ∑ a, mass a = 1

namespace Law

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C]
  (p : Law A) {f g : A → ℝ}

include p in
theorem nonempty : Nonempty A := by
  by_contra! h
  have := p.total
  simp at this

theorem le_one (a : A) : p.mass a ≤ 1 :=
  (Finset.single_le_sum (f := p.mass) (fun b _ => (p.positive b).le)
    (Finset.mem_univ a)).trans_eq p.total

/-- Expectation of a scalar observation. -/
def mean (f : A → ℝ) : ℝ := ∑ a, p.mass a * f a

@[simp] theorem mean_const (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, p.total, one_mul]

theorem mean_mono (h : ∀ a, f a ≤ g a) : p.mean f ≤ p.mean g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.positive a).le

theorem mean_nonneg (h : ∀ a, 0 ≤ f a) : 0 ≤ p.mean f :=
  (p.mean_const 0).symm.le.trans (p.mean_mono h)

theorem mean_pos (h : ∀ a, 0 < f a) : 0 < p.mean f := by
  have := p.nonempty
  exact Finset.sum_pos (fun a _ => mul_pos (p.positive a) (h a)) Finset.univ_nonempty

theorem mean_le {c : ℝ} (h : ∀ a, f a ≤ c) : p.mean f ≤ c :=
  (p.mean_mono h).trans_eq (p.mean_const c)

theorem le_mean {c : ℝ} (h : ∀ a, c ≤ f a) : c ≤ p.mean f :=
  (p.mean_const c).symm.le.trans (p.mean_mono h)

theorem abs_mean_le (f : A → ℝ) : |p.mean f| ≤ p.mean (fun a => |f a|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_pos (p.positive a)]

theorem abs_mean_bound {c : ℝ} (h : ∀ a, |f a| ≤ c) : |p.mean f| ≤ c :=
  (p.abs_mean_le f).trans (p.mean_le h)

theorem mean_add (f g : A → ℝ) : p.mean (fun a => f a + g a) = p.mean f + p.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (f g : A → ℝ) : p.mean (fun a => f a - g a) = p.mean f - p.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_const (f : A → ℝ) (c : ℝ) : p.mean (fun a => f a * c) = p.mean f * c := by
  simp only [mean, ← mul_assoc, Finset.sum_mul]

theorem mean_const_mul (c : ℝ) (f : A → ℝ) : p.mean (fun a => c * f a) = c * p.mean f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem mean_sum (s : Finset I) (f : I → A → ℝ) :
    p.mean (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, p.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Integrating a second report over the first is the effective output law. -/
def bind (K : A → Law B) : Law B where
  mass b := p.mean (fun a => (K a).mass b)
  positive b := p.mean_pos fun a => (K a).positive b
  total := by
    rw [← p.mean_sum Finset.univ (fun b a => (K a).mass b)]
    simp [total]

@[simp] theorem bind_mass (K : A → Law B) (b : B) :
    (p.bind K).mass b = p.mean (fun a => (K a).mass b) := rfl

theorem bind_lower (K : A → Law B) {m : ℝ} (hm : ∀ a b, m ≤ (K a).mass b) (b : B) :
    m ≤ (p.bind K).mass b := p.le_mean (fun a => hm a b)

theorem bind_mean (K : A → Law B) (f : B → ℝ) :
    (p.bind K).mean f = p.mean (fun a => (K a).mean f) := by
  simp only [mean, bind_mass, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem bind_assoc (K : A → Law B) (L : B → Law C) :
    (p.bind K).bind L = p.bind (fun a => (K a).bind L) := by
  ext c
  exact p.bind_mean K (fun b => (L b).mass c)

/-- Two reports made independently given a hidden input. -/
def pair (q : Law B) : Law (A × B) where
  mass x := p.mass x.1 * q.mass x.2
  positive x := mul_pos (p.positive x.1) (q.positive x.2)
  total := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, total]

theorem pair_mean (q : Law B) (f : A × B → ℝ) :
    (p.pair q).mean f = p.mean (fun a => q.mean (fun b => f (a, b))) := by
  rw [mean, Fintype.sum_prod_type]
  simp only [mean, pair, Finset.mul_sum, mul_assoc]

theorem pair_factor (q : Law B) (f : A → ℝ) (g : B → ℝ) :
    (p.pair q).mean (fun x => f x.1 * g x.2) = p.mean f * q.mean g := by
  rw [p.pair_mean]
  simp only [mean_const_mul, mean_mul_const]

variable [Fintype I] [DecidableEq I]

/-- Reports at the different sites of a finite array use independent coins. -/
def array (K : I → Law A) : Law (I → A) where
  mass x := ∏ i, (K i).mass (x i)
  positive x := Finset.prod_pos fun i _ => (K i).positive (x i)
  total := by
    rw [← Fintype.prod_sum (fun i a => (K i).mass a)]
    simp [total]

theorem array_factor (K : I → Law A) (f : I → A → ℝ) :
    (array K).mean (fun x => ∏ i, f i (x i)) = ∏ i, (K i).mean (f i) := by
  simp only [mean, array, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (K i).mass a * f i a)).symm

/-- Coarse reports in distinct blocks remain conditionally independent
after averaging the fine reports, for every hidden input separately. -/
theorem array_bind (K : I → Law A) (T : I → A → Law B) :
    (array K).bind (fun x => array (fun i => T i (x i))) =
      array (fun i => (K i).bind (T i)) := by
  ext y
  exact array_factor K (fun i a => (T i a).mass (y i))

end Law
end UniqueCFT.Report
end
