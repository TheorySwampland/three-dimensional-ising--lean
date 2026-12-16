module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterating the common-slope correction. An error of relative
size δ at slope k is paid for with δ²/k out of the lower slope.
Neither the number of levels nor the final error radius enters
this estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {N n : ℕ} {k r L m δ : ℝ} {U : E → E} {K : E → Set E}

def Nets (S : Set E) (N : ℕ) : Prop :=
  ∀ r > (0:ℝ), ∃ t : Finset E, (t : Set E) ⊆ S ∧ PackingBound r N t ∧
    ∀ x ∈ S, ∃ z ∈ t, ‖x-z‖ ≤ r

def charge (N : ℕ) (k δ : ℝ) := 8*N*δ^2/k

theorem charge_nonneg (N : ℕ) (hk : 0 < k) (δ : ℝ) : 0 ≤ charge N k δ := by
  unfold charge
  positivity

private theorem charge_sq (N : ℕ) (hk : 1 ≤ k) (hm : m ≤ 1/2) (δ : ℝ) :
    (k-m)^2+8*N*δ^2 ≤ (k-(m-charge N k δ))^2 := by
  have hp := zero_lt_one.trans_le hk
  have h := mul_le_mul_of_nonneg_left (show k ≤ 2*(k-m) by linarith only [hk,hm])
    (charge_nonneg N hp δ)
  have he : charge N k δ*k = 8*N*δ^2 := div_mul_cancel₀ _ hp.ne'
  linarith only [h,he,sq_nonneg (charge N k δ)]

variable [CompleteSpace E]

theorem quadratic (hN : Nets S N) (hS : Convex ℝ S)
    (hk : 1 ≤ k) (hl : L ≤ k) (hm : m ≤ 1/2) (hr : 0 < r)
    (hc : ∀ x ∈ S, IsClosed (K x)) (hv : ∀ x ∈ S, Convex ℝ (K x))
    (h : FitsFive K S r k δ U)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Increment L m x y (U x) (U y)) :
    ∃ V : E → E, (∀ x ∈ S, V x ∈ K x ∧ ‖V x-U x‖ ≤ 2*(δ*r)) ∧
      ∀ x ∈ S, ∀ y ∈ S, Increment k (m-charge N k δ) x y (V x) (V y) := by
  obtain ⟨t,ht,hp,hn⟩ := hN r hr
  exact correct h hc hv hr hp ht hn hS (charge_sq N hk hm δ)
    (by linarith only [hk,hm,charge_nonneg N (zero_lt_one.trans_le hk) δ]) hl hi

def transition (S : Set E) (K J : E → Set E) (k δ : ℝ) : Prop :=
  (∀ x ∈ S, IsClosed (J x)) ∧ (∀ x ∈ S, Convex ℝ (J x)) ∧
    ∃ r > (0:ℝ), ∀ x ∈ S, ∀ u ∈ K x, ∃ w,
      ‖u-w‖ ≤ δ*r ∧ ∀ y ∈ S, ‖y-x‖ < 5*r → k • (y-x)+w ∈ J y

theorem levels (hN : Nets S N) (hS : Convex ℝ S)
    {K : ℕ → E → Set E} {k δ : ℕ → ℝ}
    (hk : 1 ≤ k 0) (hl : Monotone k)
    (hz : ∀ x ∈ S, k 0 • x ∈ K 0 x)
    (h : ∀ i < n, transition S (K i) (K (i+1)) (k (i+1)) (δ i)) :
    ∃ V : E → E, (∀ x ∈ S, V x ∈ K n x) ∧
      ∀ x ∈ S, ∀ y ∈ S, Increment (k n)
        (1/2 - ∑ i ∈ Finset.range n, charge N (k (i+1)) (δ i)) x y (V x) (V y) := by
  induction n with
  | zero =>
    refine ⟨fun x => k 0 • x,hz,fun x _ y _ => ?_⟩
    rw [Increment,← smul_sub,sub_self,norm_zero,Finset.range_zero,Finset.sum_empty]
    exact mul_nonneg (by linarith only [hk]) (norm_nonneg _)
  | succ n ih =>
    obtain ⟨V,hV,hI⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨hc,hv,r,hr,hf⟩ := h n (Nat.lt_succ_self _)
    have hp (i : ℕ) : 1 ≤ k i := hk.trans (hl (Nat.zero_le i))
    have hh : 0 ≤ ∑ i ∈ Finset.range n, charge N (k (i+1)) (δ i) :=
      Finset.sum_nonneg fun i _ => charge_nonneg N (zero_lt_one.trans_le (hp _)) _
    obtain ⟨W,hW,hJ⟩ := quadratic hN hS (hp _) (hl (Nat.le_succ n))
      (sub_le_self _ hh) hr hc hv (fun x hx => hf _ hx _ (hV x hx)) hI
    rw [Finset.sum_range_succ,← sub_sub]
    exact ⟨W,fun x hx => (hW x hx).1,hJ⟩

end UniqueCFT.Rigidity.Velocity.Pass
end
