module

public import UniqueCFT.Analysis.Rigidity.Profile.Stencil
public import UniqueCFT.Analysis.Rigidity.Profile.Configuration
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover a value from the tensor stencil lying above it. The
constant depends only on dimension and order. Pure coordinate
derivatives suffice at every intermediate point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set
open scoped ContDiff

variable {ι V : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Point ι → V} {x y : Point ι} {p : ℕ} {h t r D E : ℝ} {i : ι}

def amplification (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => stencil p p * (amplification p j + 1)

theorem amplification_pos (p j : ℕ) : 0 < amplification p j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih => exact mul_pos (stencil_pos _ _) (add_pos ih zero_lt_one)

theorem offset_exists (hh : 0 < h) (a : ℝ) :
    ∃ t ∈ Icc (0:ℝ) h, ∀ j : ℕ, ∃ k : ℤ, a + (t+j*h) = (k:ℝ)*h := by
  let u := ⌈a/h⌉
  have hl : a ≤ (u:ℝ)*h := (div_le_iff₀ hh).mp (Int.le_ceil _)
  have hr : (u:ℝ) < a/h + 1 := Int.ceil_lt_add_one _
  have hu := (lt_div_iff₀ hh).mp (sub_lt_iff_lt_add.mpr hr)
  refine ⟨(u:ℝ)*h-a,⟨by linarith only [hl],by linarith only [hu]⟩,fun j => ⟨u+j,?_⟩⟩
  push_cast
  ring

theorem move_inside (hd : dist y x ≤ r) (hi : y i = x i) (ht : t ∈ Icc 0 r) :
    dist (y+t • Pi.single i 1) x ≤ r := by
  apply (dist_pi_le_iff (dist_nonneg.trans hd)).mpr
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one,hi,
      Real.dist_eq,add_sub_cancel_left,abs_of_nonneg ht.1]
    exact ht.2
  simpa [Pi.single_apply,hj] using (dist_le_pi_dist y x j).trans hd

omit [Fintype ι] in
theorem line_shift (f : Point ι → V) (p : ℕ) (y : Point ι) (i : ι) (t : ℝ) :
    iteratedDeriv p (fun u : ℝ => f (y+u • Pi.single i 1)) t =
      iteratedDeriv p (fun u : ℝ => f (y+t • Pi.single i 1+u • Pi.single i 1)) 0 := by
  let F := fun u : ℝ => f (y+u • Pi.single i 1)
  have he : (fun u : ℝ => f (y+t • Pi.single i 1+u • Pi.single i 1)) = fun u => F (t+u) := by
    funext u
    unfold F
    rw [add_smul,add_assoc]
  rw [he,iteratedDeriv_comp_const_add]
  change iteratedDeriv p F t = iteratedDeriv p F (t+0)
  rw [add_zero]

theorem sample_bound (hh : 0 < h) (he : 0 ≤ E) (hd : 0 ≤ D)
    (hf : ∀ y, dist y x ≤ ((p:ℝ)+1)*h → ContDiffAt ℝ ∞ f y)
    (hD : ∀ y, dist y x ≤ ((p:ℝ)+1)*h → ∀ i,
      ‖iteratedDeriv p (fun t : ℝ => f (y+t • Pi.single i 1)) 0‖ ≤ D)
    (hE : ∀ z : Grid ι, dist (h • realPoint z) x ≤ ((p:ℝ)+1)*h →
      ‖f (h • realPoint z)‖ ≤ E) :
    ‖f x‖ ≤ amplification p (Fintype.card ι)*(E+h^p*D) := by
  let R := ((p:ℝ)+1)*h
  let G := E+h^p*D
  have hg : 0 ≤ G := by unfold G; positivity
  have hw (s : Finset ι) (y : Point ι) (hy : dist y x ≤ R)
      (hu : ∀ i ∈ s, y i = x i) (hz : ∀ i ∉ s, ∃ k : ℤ, y i = (k:ℝ)*h) :
      ‖f y‖ ≤ amplification p s.card * G := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      choose z hz' using fun i => hz i (Finset.notMem_empty i)
      have h₁ : y = h • realPoint z := by
        funext i
        exact (hz' i).trans (mul_comm _ _)
      subst y
      rw [Finset.card_empty,amplification,one_mul]
      exact (hE z hy).trans (le_add_of_nonneg_right (by positivity))
    | @insert i s hi ih =>
      obtain ⟨a,ha,hn⟩ := offset_exists hh (y i)
      have hui := hu i (Finset.mem_insert_self _ _)
      let F := fun t : ℝ => f (y+t • Pi.single i 1)
      have hc (t) (ht : t ∈ Icc 0 R) : ContDiffAt ℝ ∞ F t :=
        (hf _ (move_inside hy hui ht)).comp t (by fun_prop)
      have hv (t) (ht : t ∈ Icc 0 R) : ‖iteratedDeriv p F t‖ ≤ D := by
        unfold F
        rw [line_shift]
        exact hD _ (move_inside hy hui ht) i
      have hj (j : ℕ) (hj : j ≤ p) : ‖F (a+j*h)‖ ≤ amplification p s.card * G := by
        have hm : a+j*h ∈ Icc 0 R := by
          have hl : (j:ℝ) ≤ p := by exact_mod_cast hj
          unfold R
          exact ⟨add_nonneg ha.1 (by positivity),
            by linarith only [ha.2,mul_le_mul_of_nonneg_right hl hh.le]⟩
        refine ih _ (move_inside hy hui hm) ?_ ?_
        · intro k hk
          have hki : k ≠ i := fun he => hi (he ▸ hk)
          simpa [Pi.single_apply,hki] using hu k (Finset.mem_insert_of_mem hk)
        intro k hk
        by_cases hki : k = i
        · subst k
          simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one] using hn j
        simpa [Pi.single_apply,hki] using hz k (by simp [hk,hki])
      have ht := stencil_line hh ha (mul_nonneg (amplification_pos _ _).le hg) hd hc hj hv
      rw [show F 0 = f y by simp [F]] at ht
      rw [Finset.card_insert_of_notMem hi,amplification,mul_assoc,add_mul,one_mul]
      exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (le_add_of_nonneg_left he)) (stencil_pos _ _).le)
  exact hw Finset.univ x (by rw [dist_self]; unfold R; positivity)
    (fun _ _ => rfl) (fun i hi => False.elim (hi (Finset.mem_univ i)))

end UniqueCFT.Rigidity.Profile
end
