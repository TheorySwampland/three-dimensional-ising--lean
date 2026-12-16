module

public import UniqueCFT.Analysis.Rigidity.Approx.Divisible
public import UniqueCFT.Analysis.Rigidity.Approx.Resolution
public import UniqueCFT.Analysis.Rigidity.Approx.Independent
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! Retaining a principal divisor through the successive corrections
of a triangular system. Two powers of the divisor suffice to preserve
each diagonal derivative up to multiplication by a unit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {τ δ : Type} {a d d' f : MvPowerSeries τ ℂ} {m n k : ℕ}

theorem associated_of_dvd_square (ha : constantCoeff a = 0)
    (hd : d ∣ a) (he : a^2 ∣ d' - d) : Associated d d' := by
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := he
  have hu : IsUnit (1+x*a*y) := by
    rw [isUnit_iff_constantCoeff]
    simp [ha]
  refine ⟨hu.unit,?_⟩
  rw [hu.unit_spec]
  calc
    d * (1+x*a*y) = d + a^2*y := by rw [hx]; ring
    _ = d' := by rw [← hy,add_sub_cancel]

theorem square_residual (ha : constantCoeff a = 0) (hd : d ∣ a)
    (hf : a^(m+2) ∣ f) (hm : 0 < m) :
    ∃ c, constantCoeff c = 0 ∧ a^m ∣ c ∧ f = d^2*c := by
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := hf
  refine ⟨a^m*(x^2*y),?_,dvd_mul_right _ _,?_⟩
  · simp [ha,zero_pow hm.ne']
  rw [hy,pow_add,hx]
  ring

/-- At level k the first k equations are solved exactly. The
remaining errors are simultaneously divisible by a^m. -/
structure Ready (g : Fin n → MvPowerSeries δ ℂ) (j : Fin n ↪ δ)
    (a : MvPowerSeries τ ℂ) (p : δ → MvPowerSeries τ ℂ) (k m : ℕ) : Prop where
  conv : ∀ i, Conv (p i)
  centered : ∀ i, constantCoeff (p i) = 0
  solved : ∀ i : Fin n, i.val < k → subst p (g i) = 0
  error : ∀ i, a^m ∣ subst p (g i)
  divisor : ∀ i, subst p (pderiv (j i) (g i)) ∣ a

variable [Finite δ] [Finite τ] {g : Fin n → MvPowerSeries δ ℂ}
    {j : Fin n ↪ δ} {p q : δ → MvPowerSeries τ ℂ}

theorem Ready.advance (h : Ready g j a p k (m+2)) (ha : constantCoeff a = 0)
    (hm : 2 ≤ m) (hk : k < n)
    (ht : ∀ i l, i < l → pderiv (j l) (g i) = 0)
    (hc : ∀ i, Conv (q i)) (hz : ∀ i, constantCoeff (q i) = 0)
    (he : ∀ i, a^m ∣ q i - p i) (ho : ∀ i, i ≠ j ⟨k,hk⟩ → q i = p i)
    (hs : subst q (g ⟨k,hk⟩) = 0) : Ready g j a q (k+1) m := by
  have ha' : constantCoeff (a^m) = 0 := by
    rw [map_pow,ha,zero_pow (show m ≠ 0 by omega)]
  refine ⟨hc,hz,?_,?_,?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|ht'
    · rwa [show i = ⟨k,hk⟩ from Fin.ext e]
    exact (subst_independent (ht i ⟨k,hk⟩ ht') hz h.centered ho).trans (h.solved i ht')
  · intro i
    have hd := subst_dvd (g i) h.centered ha' he
    have hp := (pow_dvd_pow a (Nat.le_add_right m 2)).trans (h.error i)
    simpa only [sub_add_cancel] using dvd_add hd hp
  intro i
  have hd := (pow_dvd_pow a hm).trans (subst_dvd (pderiv (j i) (g i)) h.centered ha' he)
  exact (associated_of_dvd_square ha (h.divisor i) hd).dvd'.trans (h.divisor i)

end UniqueCFT.Rigidity.Approx
end
