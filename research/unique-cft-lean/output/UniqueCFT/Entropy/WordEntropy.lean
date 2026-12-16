module

public import UniqueCFT.Entropy.WordOptimal
public import UniqueCFT.Entropy.WordMutual
public import UniqueCFT.Entropy.Kosaki.Scalar

/-!
# Integrating the two-spectrum formula

All logarithms are multiplied by their actual transition weights.
A reference eigenvalue may vanish whenever the corresponding weight
vanishes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

open MeasureTheory Set Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ω : H} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {R : Spectrum M ι}

def entropy (R : Spectrum M ι) (Ω : H) : ℝ :=
  -∑ i, R.weights Ω i * Real.log (R.weights Ω i)

private def atom (a b w t : ℝ) : ℝ := w * (1 / (b/a + t) - 1 / (1+t))

private theorem atom_integral {a b w : ℝ} (hs : w ≠ 0 → 0 < a ∧ 0 < b) :
    IntegrableOn (atom a b w) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), atom a b w t) = w * (Real.log a - Real.log b) := by
  by_cases hw : w = 0
  · refine ⟨?_, by simp [atom, hw]⟩
    unfold atom
    simp only [hw, zero_mul]
    exact integrableOn_zero
  obtain ⟨ha, hb⟩ := hs hw
  have hp := div_pos hb ha
  refine ⟨(Kosaki.integrableOn_sub hp).const_mul _, ?_⟩
  unfold atom
  rw [integral_const_mul, Kosaki.integral_sub hp, Real.log_div hb.ne' ha.ne', neg_sub]

private theorem atom_eq {a b w : ℝ} (ha : w ≠ 0 → 0 < a) (t : ℝ) :
    atom a b w t = w * a / (b + t*a) - w * (1 / (1+t)) := by
  by_cases hw : w = 0
  · simp [atom, hw]
  have he : b / a + t = (b + t*a) / a := by
    rw [add_div, mul_div_cancel_right₀ _ (ha hw).ne']
  rw [atom, he, mul_sub, div_div_eq_mul_div, one_mul, ← mul_div_assoc]

theorem Diagonal.integral (S : Spectrum M κ) (hR : R.Diagonal Ω) (hΩ : ‖Ω‖ = 1)
    {w : κ → ℝ} (hs : ∀ j, 0 < S.weights Ω j → 0 < w j)
    {G : ℝ → ℝ} (he : ∀ t, 0 < t → G t =
      ∑ i, ∑ j, R.overlap S Ω i j * R.weights Ω i / (w j + t * R.weights Ω i)) :
    entropyIntegral G = -R.entropy Ω - ∑ j, S.weights Ω j * Real.log (w j) := by
  let f (i : ι) (j : κ) := atom (R.weights Ω i) (w j) (R.overlap S Ω i j)
  have h₀ (i : ι) (j : κ) (hn : R.overlap S Ω i j ≠ 0) :
      0 < R.weights Ω i ∧ 0 < w j :=
    ⟨(hR.positive S hn).1, hs j (hR.positive S hn).2⟩
  have hi (i : ι) (j : κ) : IntegrableOn (f i j) (Ioi 0) := (atom_integral (h₀ i j)).1
  have hsum : EqOn (integrand G) (fun t => ∑ i, ∑ j, f i j t) (Ioi 0) := by
    intro t ht
    have hh (i : ι) (j : κ) : f i j t =
        R.overlap S Ω i j * R.weights Ω i / (w j + t * R.weights Ω i) -
        R.overlap S Ω i j * (1 / (1+t)) :=
      atom_eq (fun hn => (h₀ i j hn).1) t
    simp only [integrand, he t ht, hh, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hR.row S, R.sum_weights hΩ, one_mul]
  have heq : entropyIntegral G =
      ∑ i, ∑ j, R.overlap S Ω i j * (Real.log (R.weights Ω i) - Real.log (w j)) := by
    unfold entropyIntegral
    rw [setIntegral_congr_fun measurableSet_Ioi hsum,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => (atom_integral (h₀ i j)).2
  rw [heq, entropy, neg_neg]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => R.overlap S Ω i j * Real.log (w j))]
  simp only [← Finset.sum_mul, hR.row S, hR.column S]

/-- Spectral entropy is independent of the chosen diagonal chart. -/
theorem Diagonal.entropy_eq {S : Spectrum M κ} (hR : R.Diagonal Ω) (hS : S.Diagonal Ω) :
    R.entropy Ω = S.entropy Ω := by
  have e (i : ι) (j : κ) : R.overlap S Ω i j * Real.log (R.weights Ω i) =
      R.overlap S Ω i j * Real.log (S.weights Ω j) := by
    by_cases hz : R.overlap S Ω i j = 0
    · simp [hz]
    have h₁ := hR.left i (S.ray j).mem
    have h₂ := hS.right j (R.ray i).mem
    have hx : (R.ray i).coeff (S.ray j).p = (S.ray j).coeff (R.ray i).p := by
      simpa only [mul_one, one_mul] using
        (R.ray i).exchange (S.ray j) (show (1 : H →L[ℂ] H) ∈ M from one_mem M)
    rw [← hx] at h₂
    have hn : (R.ray i).coeff (S.ray j).p ≠ 0 := by
      intro h
      rw [hR.overlap_eq S i j, h, mul_zero, Complex.ofReal_eq_zero] at h₁
      exact hz h₁
    rw [Complex.ofReal_injective (mul_right_cancel₀ hn (h₁.symm.trans h₂))]
  unfold entropy
  congr 1
  calc
    _ = ∑ i, ∑ j, R.overlap S Ω i j * Real.log (R.weights Ω i) := by
      simp only [← Finset.sum_mul, hR.row S]
    _ = _ := by
      simp_rw [e]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hR.column S]

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
