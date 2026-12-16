module

public import UniqueCFT.Entropy.WordOverlap
public import UniqueCFT.Entropy.WordStationary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit optimum for a pair of finite matrix factors

One family of minimal projections diagonalizes the joint state. The
other comes from the product of the two marginal spectra. The stationary
equation separates at their overlaps, with zero rows allowed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B M : VonNeumannAlgebra H} {Ω : H} {ι κ τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype τ] {t : ℝ}

namespace Spectrum

variable (R : Spectrum M ι) (S : Spectrum M κ) (w : κ → ℝ)

/-- Adjoint of a maximizing operator. -/
def optimum (Ω : H) (t : ℝ) : H →L[ℂ] H :=
  ∑ i, ∑ j, ((R.weights Ω i / (w j + t * R.weights Ω i) : ℝ) : ℂ) •
    ((R.ray i).p * (S.ray j).p)

theorem optimum_mem (Ω : H) (t : ℝ) : R.optimum S w Ω t ∈ M :=
  sum_mem fun i _ => sum_mem fun j _ =>
    M.toStarSubalgebra.smul_mem (mul_mem (R.ray i).mem (S.ray j).mem) _

private theorem scalar {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (z : ℂ) :
    (a : ℂ) * z = (t : ℂ) * (((a / (b + t*a) : ℝ) : ℂ) * (a * z)) +
      ((a / (b + t*a) : ℝ) : ℂ) * (b * z) := by
  rcases ha.eq_or_lt with rfl | hp
  · simp
  have hn : b + t*a ≠ 0 := (add_pos_of_nonneg_of_pos hb (mul_pos ht hp)).ne'
  have he : (a / (b + t*a)) * (b + t*a) = a := div_mul_cancel₀ _ hn
  have hc := congrArg Complex.ofReal he
  rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul] at hc
  calc
    _ = (((a / (b+t*a) : ℝ) : ℂ) * (b + t*a)) * z :=
      congrArg (fun x : ℂ => x*z) hc.symm
    _ = _ := by ring

theorem equation (hR : R.Diagonal Ω) (hw : ∀ j, 0 ≤ w j) (ht : 0 < t)
    (y : H →L[ℂ] H) (hy : y ∈ M) :
    expect Ω y = (t : ℂ) * expect Ω (R.optimum S w Ω t * y) +
      S.mix w (y * R.optimum S w Ω t) := by
  have he : expect Ω y =
      ∑ i, ∑ j, expect Ω ((R.ray i).p * ((S.ray j).p * y)) := by
    simp only [← map_sum, ← Finset.mul_sum, ← Finset.sum_mul, S.total, R.total, one_mul]
  rw [he]
  simp only [optimum, Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_assoc (R.ray i).p, ← mul_assoc y, S.mix_right, hR.left i (mul_mem (S.ray j).mem hy),
    ← (R.ray i).exchange (S.ray j) hy]
  exact scalar ((R.ray i).weight_nonneg Ω) (hw j) ht _

theorem optimum_value (hR : R.Diagonal Ω) (t : ℝ) :
    (expect Ω (star (R.optimum S w Ω t))).re = ∑ i, ∑ j,
      R.overlap S Ω i j * R.weights Ω i / (w j + t * R.weights Ω i) := by
  rw [expect_star, Complex.star_def, Complex.conj_re]
  simp only [optimum, map_sum, map_smul, smul_eq_mul, hR.overlap_eq S, Complex.re_sum,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem resolvent_sum {R : Spectrum A ι} {S : Spectrum B κ} {T : Spectrum (join A B) τ}
    (hf : Factor A) (hab : Apart A B) (hΩ : ‖Ω‖ = 1)
    (hr : R.Diagonal Ω) (hs : S.Diagonal Ω) (ht' : T.Diagonal Ω) (ht : 0 < t) :
    resolvent Ω A B t =
      ∑ i, ∑ j, T.overlap (R.product S hf hab) Ω i j * T.weights Ω i /
        (R.independent S Ω j + t * T.weights Ω i) := by
  let W := R.product S hf hab
  let v := R.independent S Ω
  have hv : ∀ j, 0 ≤ v j := fun j =>
    mul_nonneg ((R.ray j.1).weight_nonneg Ω) ((S.ray j.2).weight_nonneg Ω)
  refine Eq.trans ?_ (T.optimum_value W v ht' t)
  apply resolvent_of_equation hf hab hΩ ht
    (φ := W.mix v) (fun _ ha _ hb => R.product_mix S hf hab hr hs ha hb)
    (star_mem (T.optimum_mem W v Ω t))
  intro y hy
  rw [star_star]
  exact T.equation W v ht' hv ht y hy

end Spectrum
end UniqueCFT.Entropy.PulseWord.Algebra
end
