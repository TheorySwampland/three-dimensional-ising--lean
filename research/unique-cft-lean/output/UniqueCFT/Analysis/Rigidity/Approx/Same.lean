module

public import UniqueCFT.Analysis.Rigidity.Approx.Contact
public import Mathlib.RingTheory.MvPowerSeries.Order

/-! Agreement through total degree N−1 is respected by every
centered substitution and follows from divisibility by the Nth
power of an element of the maximal ideal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ τ : Type} [Finite σ] [Finite τ] {N : ℕ}
    {f g h k : MvPowerSeries τ ℂ} {a b : σ → MvPowerSeries τ ℂ}

theorem Same.trunc (e : Same N f g) : truncTotal N f = truncTotal N g := by
  ext i
  rw [coeff_truncTotal_eq_ite,coeff_truncTotal_eq_ite]
  split
  · exact e i ‹_›
  rfl

theorem same_iff_trunc : Same N f g ↔ truncTotal N f = truncTotal N g := by
  refine ⟨Same.trunc,fun e i hi => ?_⟩
  rw [← coeff_truncTotal f hi,← coeff_truncTotal g hi,e]

theorem Same.subst (F : MvPowerSeries σ ℂ)
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (e : ∀ i, Same N (a i) (b i)) :
    Same N (MvPowerSeries.subst a F) (MvPowerSeries.subst b F) := by
  rw [same_iff_trunc,truncTotal_subst ha,truncTotal_subst hb]
  simp_rw [fun i => (e i).trunc]

theorem Same.subst_right {F G : MvPowerSeries σ ℂ}
    (e : Same N F G) (ha : ∀ i, constantCoeff (a i) = 0) :
    Same N (MvPowerSeries.subst a F) (MvPowerSeries.subst a G) := by
  rw [same_iff_trunc,truncTotal_subst ha,truncTotal_subst (f := G) ha,e.trunc]

omit [Finite τ] in
theorem Same.add (e : Same N f g) (e' : Same N h k) : Same N (f+h) (g+k) := by
  intro i hi
  rw [map_add,map_add,e i hi,e' i hi]

omit [Finite τ] in
theorem Same.sub (e : Same N f g) (e' : Same N h k) : Same N (f-h) (g-k) := by
  intro i hi
  rw [map_sub,map_sub,e i hi,e' i hi]

theorem Same.mul (e : Same N f g) (e' : Same N h k) : Same N (f*h) (g*k) := by
  intro i hi
  rw [← coeff_truncTotal_mul_truncTotal_eq_coeff_mul f h hi,
    ← coeff_truncTotal_mul_truncTotal_eq_coeff_mul g k hi,e.trunc,e'.trunc]

theorem Same.pow (e : Same N f g) (m : ℕ) : Same N (f^m) (g^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact Same.refl _ _
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul e

omit [Finite τ] in
theorem Same.of_dvd (ha : constantCoeff h = 0) (he : h^N ∣ f-g) : Same N f g := by
  obtain ⟨q,hq⟩ := he
  have hb : (N : ℕ∞) ≤ (f-g).order := by
    rw [hq]
    have hp : (N : ℕ∞) ≤ (h^N).order := by
      apply le_trans _ (le_order_pow _)
      simpa only [nsmul_eq_mul,mul_one] using
        nsmul_le_nsmul_right (one_le_order_iff_constCoeff_eq_zero.mpr ha) N
    exact hp.trans (le_self_add.trans le_order_mul)
  intro d hd
  have h' : coeff d (f-g) = 0 := coeff_of_lt_order ((Nat.cast_lt.mpr hd).trans_le hb)
  rwa [map_sub,sub_eq_zero] at h'

end UniqueCFT.Rigidity.Approx
end
