module

public import UniqueCFT.Lattice.Report.Null.Marker
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel

/-! Leading finite differences of a linear readout. The top surviving
difference is translation invariant. Its dilation factor and inversion
sign follow without choosing polynomial coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E H : Type} [CommRing A] [AddCommGroup E] [Module A E]
    [AddCommGroup H] [Module A H] {L : E →ₗ[A] H} {T R I S : Module.End A E} {k b : ℕ}

def leading (T : Module.End A E) (L : E →ₗ[A] H) (k : ℕ) : E →ₗ[A] H :=
  L.comp ((T-1)^k)

theorem leading_apply (T : Module.End A E) (L : E →ₗ[A] H) (k : ℕ) (x : E) :
    leading T L k x = L (((T-1)^k) x) := rfl

theorem leading_shift (hz : ∀ x, leading T L (k+1) x = 0) (x : E) :
    leading T L k (T x) = leading T L k x := by
  have he := hz x
  rw [leading_apply,pow_succ,mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,
    map_sub,map_sub,sub_eq_zero] at he
  exact he

private theorem iteration {Y : E →ₗ[A] H} {c : A}
    (h : ∀ x, Y (T x) = c • Y x) (k : ℕ) (x : E) :
    Y ((T^k) x) = c^k • Y x := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_smul]
  | succ k ih => rw [pow_succ',mul_apply_eq_comp,h,ih,smul_smul,pow_succ']

private theorem fixed_iteration {Y : E →ₗ[A] H} (h : ∀ x, Y (T x) = Y x) (k : ℕ) (x : E) :
    Y ((T^k) x) = Y x := by
  induction k with
  | zero => rw [pow_zero,one_apply_eq_self]
  | succ k ih => rw [pow_succ',mul_apply_eq_comp,h,ih]

theorem leading_power (hz : ∀ x, leading T L (k+1) x = 0) (b : ℕ) (x : E) :
    leading (T^b) L k x = (b:A)^k • leading T L k x := by
  let V := ∑ i ∈ Finset.range b, T^i
  have hc : Commute (T-1) V := by
    unfold V Commute SemiconjBy
    rw [mul_geom_sum,geom_sum_mul]
  have hs (u : E) : leading T L k (V u) = (b:A) • leading T L k u := by
    unfold V
    rw [LinearMap.sum_apply,map_sum]
    simp only [fixed_iteration (leading_shift hz),Finset.sum_const,Finset.card_range,
      Nat.cast_smul_eq_nsmul]
  rw [leading_apply,← mul_geom_sum,hc.mul_pow,mul_apply_eq_comp]
  exact iteration hs k x

theorem leading_coarse {C : Module.End A H}
    (hz : ∀ x, leading T L (k+1) x = 0) (hr : ∀ x, T (R x) = R ((T^b) x))
    (hl : ∀ x, L (R x) = C (L x)) (x : E) :
    leading T L k (R x) = (b:A)^k • C (leading T L k x) := by
  have h (n : ℕ) : ((T-1)^n) (R x) = R (((T^b-1)^n) x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,
        LinearMap.sub_apply,LinearMap.sub_apply,one_apply_eq_self,one_apply_eq_self,hr,map_sub]
  rw [leading_apply,h,hl,← leading_apply,leading_power hz,map_smul]

theorem leading_spin (hs : ∀ x, T (S x) = S (T x)) (hl : ∀ x, L (S x) = L x) (x : E) :
    leading T L k (S x) = leading T L k x := by
  have h (n : ℕ) : ((T-1)^n) (S x) = S (((T-1)^n) x) := by
    induction n with
    | zero => rw [pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,LinearMap.sub_apply,
        LinearMap.sub_apply,one_apply_eq_self,one_apply_eq_self,hs,map_sub]
  rw [leading_apply,h,hl,leading_apply]

theorem leading_invert (hz : ∀ x, leading T L (k+1) x = 0)
    (hi : ∀ x, T (I (T x)) = I x) (hl : ∀ x, L (I x) = L x) (x : E) :
    leading T L k (I x) = (-1:A)^k • leading T L k x := by
  have hh : ∀ x, (leading T L k).comp I (T x) = (leading T L k).comp I x := by
    intro y
    rw [LinearMap.comp_apply,← leading_shift hz,hi,LinearMap.comp_apply]
  have h (n : ℕ) (y : E) : ((T-1)^n) (I ((T^n) y)) = (-1:A)^n • I (((T-1)^n) y) := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (T-1),pow_succ' T,mul_apply_eq_comp,mul_apply_eq_comp,
        LinearMap.sub_apply,one_apply_eq_self,hi,
        show T ((T^n) y) = (T^n) (T y) by rw [← mul_apply_eq_comp,← pow_succ',pow_succ,mul_apply_eq_comp],
        map_sub,ih,ih,← smul_sub,mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,
        map_sub,map_sub,pow_succ, mul_smul,neg_one_smul,neg_sub]
  exact (fixed_iteration hh k x).symm.trans (show leading T L k (I ((T^k) x)) = _ by
    rw [leading_apply,h,map_smul,hl,leading_apply])

end UniqueCFT.Report.Null
end
