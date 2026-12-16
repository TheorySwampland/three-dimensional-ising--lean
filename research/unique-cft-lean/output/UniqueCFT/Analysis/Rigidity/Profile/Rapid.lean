module

public import UniqueCFT.Analysis.Rigidity.Profile.Reverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform reverse approximation on polynomial windows. The lattice
separation can grow as slowly as any fixed positive root of the mesh
factor. All constants are independent of the lattice node. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {b p n k Q A d N : ℕ} {D L s K : ℝ}

theorem rapid_bound (hb : 2 ≤ b) (hd : 0 ≤ D) (hk : D ≤ (b:ℝ)^k)
    (hK : 0 ≤ K) (hl : 0 ≤ L) (hL : L ≤ ((b:ℝ)^n)^A) (hs : 1 ≤ s)
    (h : (b:ℝ)^n ≤ s^d) (hp : d*(k + A*Q + N) ≤ p) :
    D^(n+1)*K*L^Q/s^p ≤ D*K/((b:ℝ)^n)^N := by
  let H := (b:ℝ)^n
  have hb' : 0 < H := pow_pos (base_pos hb) _
  have hu : D^(n+1) ≤ D*H^k := by
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ hd
    apply (pow_le_pow_left₀ hd hk n).trans_eq
    unfold H
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hm : H^(k+A*Q+N) ≤ s^p :=
    (pow_le_pow_left₀ hb'.le h _).trans
      (by rw [←pow_mul]; exact pow_le_pow_right₀ hs hp)
  refine (div_le_div₀ (by positivity : 0 ≤ D*H^k*K*(H^A)^Q)
    (mul_le_mul (mul_le_mul_of_nonneg_right hu hK) (pow_le_pow_left₀ hl hL Q)
      (pow_nonneg hl Q) (by positivity)) (pow_pos hb' _) hm).trans_eq ?_
  rw [div_eq_div_iff (by positivity) (pow_ne_zero _ hb'.ne'),pow_add,pow_add,←pow_mul]
  ring

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V]
    {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V}

theorem Scheme.rapid (h : Scheme b δ C f) (A d N : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ n z, extent z ≤ ((b:ℝ)^n)^A →
      1 ≤ δ.val (realPoint z) → (b:ℝ)^n ≤ δ.val (realPoint z)^d →
      dist (normalized C f n z) (kernel b C f (site b n z)) ≤ W/((b:ℝ)^n)^N := by
  let D := ‖C.symm.toContinuousLinearMap‖
  have hd : 0 ≤ D := norm_nonneg _
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt D (base_one h.base)
  obtain ⟨Q,hQ⟩ := h.change
  obtain ⟨p₀,hp₀⟩ := order_exists h.base (by norm_num : (0:ℝ) < 1/2) D Q
  let p := max p₀ (d*(k + A*Q + N))
  have hp : D*(b:ℝ)^Q/(b:ℝ)^p ≤ 1/2 :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos (base_pos h.base) _)
      (pow_le_pow_right₀ (base_one h.base).le (le_max_left _ _))).trans hp₀
  obtain ⟨K,hK,hc⟩ := hQ p
  refine ⟨2*(D*K),by positivity,?_⟩
  intro n z hl hs ht
  apply (h.reverse hs hK hc hp n).trans
  rw [mul_div_assoc 2 (D*K)]
  exact mul_le_mul_of_nonneg_left
    (rapid_bound (p := p) (Q := Q) (N := N) h.base hd hk.le hK (extent_pos z).le hl hs ht (le_max_right _ _))
    zero_le_two

end UniqueCFT.Rigidity.Profile
end
