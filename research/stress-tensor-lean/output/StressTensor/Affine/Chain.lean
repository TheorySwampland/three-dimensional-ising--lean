module

public import StressTensor.Affine.Coarse

/-! Geometric telescoping of the two different error powers. All
comparisons take place at the same physical radius R, with odd widths
at every step, and the terminal cutoff can be enlarged. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter StressTensor.Unit
open scoped Topology

variable {X : ℝ → ℕ → ℝ → ℝ} {c r R M B ω η κ : ℝ} {s t : ℕ}

/-- Endpoint losses of the chain, retaining the initial geometric term
with its sign to close the induction. -/
theorem Short.chain (hx : Short X ω η κ B r c)
    (fit : ∀ R u : ℝ, 0 < R → 0 < u → u/R ≤ c → u*(R/u)^ω ≤ R/16)
    (hB : 0 ≤ B) (hη : 0 < η) (hκ : 0 < κ)
    (hR : 1 ≤ R) (hs : Odd s) (ht : Odd t) (hr : r ≤ (s : ℝ))
    (hst : (s : ℝ) ≤ t) (hc : (t : ℝ) / R ≤ c)
    (hM : (R / t)^ω ≤ M) (hm : (t : ℝ) * M ≤ R/16)
    (n : ℕ) (hn : (t : ℝ) ≤ 3^(n+1) * s) :
    |X R t M - X R s ((R/s)^ω)| ≤ B * ((3 + factor η) * geometric η R t +
      2 * rigid κ R s - factor η * geometric η R s) := by
  have hp := zero_lt_one.trans_le hR
  have near (u : ℕ) (hu : Odd u) (hu' : r ≤ (u:ℝ)) (hut : (u:ℝ) ≤ t)
      (hh : (t:ℝ) ≤ 3*u) :
      |X R t M - X R u ((R/u)^ω)| ≤ B * ((3 + factor η) * geometric η R t +
        2 * rigid κ R u - factor η * geometric η R u) := by
    have hup : 0 < (u : ℝ) := by exact_mod_cast hu.pos
    have hg := mul_le_mul_of_nonneg_left (geometric_mono hη hp hup hut) (factor_pos hη).le
    have hn' : 0 ≤ rigid κ R u := by unfold rigid; positivity
    refine (hx R u t M hR hu ht hu' hut hh hc hM hm).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hg,hn']) hB
  induction n generalizing s with
  | zero => exact near s hs hr hst (by simpa using hn)
  | succ n ih =>
    by_cases hh : (t:ℝ) ≤ 3*s
    · exact near s hs hr hst hh
    have hsp : 0 < (s:ℝ) := by exact_mod_cast hs.pos
    have hu : Odd (3*s) := Odd.mul (by decide : Odd 3) hs
    have hu' : (↑(3*s) : ℝ) = 3*s := by push_cast; rfl
    have hsu : (s:ℝ) ≤ ↑(3*s) := by rw [hu']; linarith
    have hut : (↑(3*s) : ℝ) ≤ t := by rw [hu']; exact (not_le.mp hh).le
    have hub := (div_le_div_of_nonneg_right hut hp.le).trans hc
    have hsmall := fit R _ hp (hsp.trans_le hsu) hub
    have he := hx R s (3*s) _ hR hs hu hr hsu hu'.le hub le_rfl hsmall
    have hupp : (t : ℝ) ≤ 3^(n+1) * ↑(3*s) := by
      rw [hu', ← mul_assoc, ← pow_succ]
      exact hn
    have hi := ih hu (hr.trans hsu) hut hupp
    have hg := geometric_triple hη hp hsp
    have hk := rigid_triple hκ hp hsp
    rw [← hu'] at hg hk
    refine (abs_sub_le _ (X R (3*s) ((R/↑(3*s : ℕ))^ω)) _).trans
      ((add_le_add hi he).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hg,hk]) hB

/-- The number of intermediate widths does not appear in either bound. -/
theorem Short.compare (hx : Short X ω η κ B r c)
    (fit : ∀ R u : ℝ, 0 < R → 0 < u → u/R ≤ c → u*(R/u)^ω ≤ R/16)
    (hB : 0 ≤ B) (hη : 0 < η) (hκ : 0 < κ)
    (hR : 1 ≤ R) (hs : Odd s) (ht : Odd t) (hr : r ≤ (s : ℝ))
    (hst : (s : ℝ) ≤ t) (hc : (t : ℝ) / R ≤ c)
    (hM : (R / t)^ω ≤ M) (hm : (t : ℝ) * M ≤ R/16) :
    |X R t M - X R s ((R/s)^ω)| ≤ B * ((3 + factor η) * ((t:ℝ)/R)^η +
      2 * ((R / s)^4 * (s:ℝ)^(-κ))) := by
  have hp := zero_lt_one.trans_le hR
  have hsp : 0 < (s : ℝ) := by exact_mod_cast hs.pos
  obtain ⟨n,_,hn⟩ := exists_nat_pow_near ((one_le_div hsp).mpr hst)
    (show (1:ℝ) < 3 by norm_num)
  have hg : 0 ≤ geometric η R s := by unfold geometric; positivity
  exact (hx.chain fit hB hη hκ hR hs ht hr hst hc hM hm n
    ((div_lt_iff₀ hsp).mp hn).le).trans
    (mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (factor_pos hη).le hg)) hB)

end StressTensor.Affine
end
