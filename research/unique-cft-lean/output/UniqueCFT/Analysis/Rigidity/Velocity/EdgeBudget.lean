module

public import UniqueCFT.Analysis.Rigidity.Velocity.EdgeTest
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! To obtain a motion of every polygon it suffices to move an
arbitrary weighted graph in the mean square sense. Neither each edge
nor each sample has to obey a prescribed speed estimate separately. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Edge

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {x w v : ι → E} {p : ι → ι → ℝ} {F : E → ℝ} {D L : ℝ}

def work (p : ι → ι → ℝ) (x v : ι → E) : ℝ :=
  ∑ i,∑ j,p i j * ⟪x i-x j,v i-v j⟫

theorem work_swap (p : ι → ι → ℝ) (x v : ι → E) : work p x v = work p v x :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [real_inner_comm]

theorem energy_add (hp : ∀ i j,p i j = p j i) (x w : ι → E) (t : ℝ) :
    energy p (w+t • x) = energy p w + 2*t*work p w x + t^2*energy p x := by
  rw [energy_shift hp,work,force_pair hp]
  ring

omit [InnerProductSpace ℝ E] in
theorem energy_nonneg (hp : ∀ i j, 0 ≤ p i j) (v : ι → E) : 0 ≤ energy p v :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hp i j) (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem energy_pos (hx : Function.Injective x) (hp : ∀ i j,0 ≤ p i j)
    (hd : ∀ i,p i i=0) (ht : 0 < ∑ i,∑ j,p i j) : 0 < energy p x := by
  have hh : ∃ i j,0 < p i j := by
    by_contra! hn
    exact ht.not_ge (sum_nonpos fun i _ => sum_nonpos fun j _ => hn i j)
  obtain ⟨i,j,h'⟩ := hh
  have hi := mem_univ i
  have hj := mem_univ j
  have hn : i ≠ j := by rintro rfl; exact h'.ne' (hd _)
  refine sum_pos' (fun a _ => sum_nonneg fun b _ => mul_nonneg (hp _ _) (sq_nonneg _))
    ⟨i,hi,sum_pos' (fun b _ => mul_nonneg (hp _ _) (sq_nonneg _)) ⟨j,hj,?_⟩⟩
  exact mul_pos h' (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hn))))

theorem Extremal.energy_eq {S : ι → Set E} (h : Extremal x S D w p) :
    energy p w = D^2*energy p x := by
  rw [energy,energy,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases (h.nonneg i j).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul,mul_zero]
  rw [h.active i j he,mul_pow,mul_left_comm]

theorem Extremal.work_eq (h : Extremal x (Cone F L x) D w p) :
    energy p w + L * work p w x = 0 := by
  have hh : (∑ i,⟪force p w i,w i+L • x i⟫) = 0 := sum_eq_zero fun _ _ => h.orthogonal _
  rw [show energy p w = work p w w by simp only [work,real_inner_self_eq_norm_sq,energy],
    work,work,force_pair h.symmetric,force_pair h.symmetric]
  simp only [inner_add_right,real_inner_smul_right,sum_add_distrib,← mul_sum] at hh
  linarith only [hh]

theorem Extremal.velocity_energy (h : Extremal x (Cone F L x) D w p) :
    energy p (w+L • x) = (L^2-D^2)*energy p x := by
  rw [energy_add h.symmetric]
  linarith only [h.energy_eq,h.work_eq]

theorem Extremal.low (h : Extremal x (Cone F L x) D w p)
    (hv : ∀ i,v i ∈ target F (x i)) : energy p w ≤ energy p (v+(-L) • x) := by
  have hm : 0 ≤ ∑ i,⟪force p w i,(v+(-L) • x) i-w i⟫ := by
    apply sum_nonneg
    intro i _
    apply h.normal
    change (v+(-L) • x) i + L • x i ∈ target F (x i)
    simpa only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,neg_smul,add_assoc,neg_add_cancel,add_zero] using hv i
  have hq := energy_shift h.symmetric w (v+(-L) • x-w) 1
  rw [one_smul,add_sub_cancel,one_mul,one_mul] at hq
  rw [hq]
  exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) hm) (energy_nonneg h.nonneg _))

theorem Extremal.test (h : Extremal x (Cone F L x) D w p)
    (hx : Function.Injective x) (hl : 1 ≤ L) (hd : L-1/2 < D)
    (hv : ∀ i,v i ∈ target F (x i)) :
    2*L*work p x v < energy p v + L*energy p x := by
  have he := h.low hv
  rw [h.energy_eq,energy_add h.symmetric,work_swap p v] at he
  have hp := energy_pos hx h.nonneg h.diagonal (by rw [h.total]; exact zero_lt_two)
  have hD : L^2-L < D^2 := by
    linarith only [pow_lt_pow_left₀ hd (by linarith only [hl]) (by decide : (2:ℕ) ≠ 0)]
  linarith only [he,mul_lt_mul_of_pos_right hD hp]

variable {S : Set E}

theorem mean_speed [FiniteDimensional ℝ E] (h₀ : 0 ∈ S) (hl : 1 ≤ L)
    (ha : ∀ T : Finset E, 0 ∈ T → (∀ x ∈ T,x ∈ S) → ∀ p : ↥T → ↥T → ℝ,
      (∀ i j,0 ≤ p i j) → (∀ i j,p i j = p j i) → (∀ i,p i i=0) → (∑ i,∑ j,p i j) = 2 →
      ∃ v : ↥T → E, (∀ i,v i ∈ target F i.val) ∧
        energy p (fun i : ↥T => i.val) ≤ work p (fun i : ↥T => i.val) v ∧
        energy p v ≤ L*energy p (fun i : ↥T => i.val)) :
    Chain.MildSpeed S F (2*L) := by
  by_contra h
  obtain ⟨T,ht,hs,D,hd,w,p,hp⟩ := obstruction h₀ hl h
  obtain ⟨v,hv,h₁,h₂⟩ := ha T ht hs p hp.nonneg hp.symmetric hp.diagonal hp.total
  have hu := hp.test Subtype.val_injective hl hd hv
  linarith only [hu,h₂,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hl)]

end UniqueCFT.Rigidity.Velocity.Edge
end
