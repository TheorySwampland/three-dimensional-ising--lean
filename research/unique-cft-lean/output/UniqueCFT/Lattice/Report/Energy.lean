module

public import UniqueCFT.Lattice.Report.Local
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A comparison of successive finite reports by a squared density
increment. The older density is its exact conditional mean. The newer
report only needs an approximation in first absolute moment after
averaging its randomization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Law

variable {X Y Z U V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
  (p : Law X)

theorem mean_comm (q : Law Y) (f : X → Y → ℝ) :
    p.mean (fun x => q.mean (f x)) = q.mean (fun y => p.mean (fun x => f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem square_mean_le (f : X → ℝ) :
    p.mean f ^ 2 ≤ p.mean (fun x => f x ^ 2) := by
  have hh := p.mean_nonneg (fun x => sq_nonneg (f x - p.mean f))
  simp_rw [show ∀ x, (f x - p.mean f) ^ 2 = f x ^ 2 - (2 * f x) * p.mean f + (p.mean f) ^ 2
    from fun x => by ring] at hh
  rw [p.mean_add, p.mean_sub, p.mean_mul_const, p.mean_const_mul, p.mean_const] at hh
  linarith only [hh]

theorem pair_bind (q : Law Y) (T : X → Law U) (S : Y → Law V) :
    (p.pair q).bind (fun z => (T z.1).pair (S z.2)) = (p.bind T).pair (q.bind S) := by
  ext z
  exact p.pair_factor q (fun x => (T x).mass z.1) (fun y => (S y).mass z.2)

/-- The two reports have independent coins conditional on this input. -/
def joint (T : X → Law Y) (S : X → Law Z) : Law (Y × Z) :=
  p.bind (fun x => (T x).pair (S x))

theorem joint_left (T : X → Law Y) (S : X → Law Z) (f : Y → ℝ) :
    (p.joint T S).mean (fun y => f y.1) = (p.bind T).mean f := by
  simp only [joint, bind_mean, pair_left]

theorem joint_right (T : X → Law Y) (S : X → Law Z) (f : Z → ℝ) :
    (p.joint T S).mean (fun z => f z.2) = (p.bind S).mean f := by
  simp only [joint, bind_mean, pair_right]

theorem joint_mixed (T : X → Law Y) (S : X → Law Z) (f : Y → ℝ) (g : Z → ℝ) :
    (p.joint T S).mean (fun a => f a.1 * g a.2) =
      p.mean (fun x => (T x).mean f * (S x).mean g) := by
  rw [joint, bind_mean]
  simp_rw [pair_factor]

/-- Projection of a microscopic density onto the first report. -/
def prediction (T : X → Law Y) (W : X → ℝ) (y : Y) : ℝ :=
  (p.posterior T y).mean W

/-- Squared density norm. For density of mean one this is one plus
the chi-square divergence relative to the given law. -/
def energy (K : X → ℝ) : ℝ := p.mean (fun x => K x ^ 2)

theorem energy_nonneg (K : X → ℝ) : 0 ≤ p.energy K :=
  p.mean_nonneg (fun _ => sq_nonneg _)

theorem energy_le {K : X → ℝ} {C : ℝ} (h : ∀ x, |K x| ≤ C) : p.energy K ≤ C ^ 2 := by
  refine p.mean_le fun x => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) _

theorem energy_prediction (T : X → Law Y) (W : X → ℝ) :
    (p.bind T).energy (p.prediction T W) =
      p.mean (fun x => (T x).mean (p.prediction T W) * W x) := by
  have hd := p.disintegrate T W (p.prediction T W)
  simp only [prediction, energy, sq, mul_comm] at hd ⊢
  exact hd

/-- The finite squared distance between the older and newer reports. -/
def increment (T : X → Law Y) (S : X → Law Z) (K : Y → ℝ) (K' : Z → ℝ) : ℝ :=
  (p.joint T S).mean (fun a => (K' a.2 - K a.1) ^ 2)

theorem increment_eq (T : X → Law Y) (S : X → Law Z) (K : Y → ℝ) (K' : Z → ℝ) :
    p.increment T S K K' = (p.bind S).energy K' + (p.bind T).energy K -
      2 * p.mean (fun x => (T x).mean K * (S x).mean K') := by
  have he (a : Y × Z) :
      (K' a.2 - K a.1) ^ 2 = (K' a.2) ^ 2 + (K a.1) ^ 2 - 2 * (K a.1 * K' a.2) := by ring
  simp only [increment, he, mean_sub, mean_add, mean_const_mul, energy]
  rw [joint_right _ _ _ (fun z => K' z ^ 2), joint_left _ _ _ (fun y => K y ^ 2),
    joint_mixed _ _ _ K K']

/-- The error term is linear in the approximation error, with no
inverse probability of a rare report. -/
theorem increment_le (T : X → Law Y) (S : X → Law Z) (W : X → ℝ) (K' : Z → ℝ)
    {C δ : ℝ} (hC : 0 ≤ C) (hK : ∀ y, |p.prediction T W y| ≤ C)
    (hδ : p.mean (fun x => |W x - (S x).mean K'|) ≤ δ) :
    p.increment T S (p.prediction T W) K' ≤
      (p.bind S).energy K' - (p.bind T).energy (p.prediction T W) + 2 * C * δ := by
  let K := p.prediction T W
  have herr : p.mean (fun x => (T x).mean K * W x) -
      p.mean (fun x => (T x).mean K * (S x).mean K') ≤ C * δ := by
    rw [← mean_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hδ hC)
    rw [← mean_const_mul]
    apply mean_mono
    intro x
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((T x).abs_mean_bound hK) (abs_nonneg _)
  rw [increment_eq, energy_prediction]
  dsimp only [K] at herr
  linarith only [herr]

end UniqueCFT.Report.Law
end
