module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectNet
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One simultaneous correction on a compact convex set. The
square of the translated Lipschitz bound increases by at most a
constant times the squared relative radius of the local corrections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z w u v : E} {r k L m m' δ : ℝ} {N : ℕ} {t : Finset E}
    {K : E → Set E} {S : Set E} {U : E → E} {B : E → Body E}

theorem batch_comparison (hr : 0 < r) (hd : ‖y-x‖ ≤ r)
    (h : ∀ z ∈ t, ‖x-z‖ < 3*r → w-k • (x-z) ∈ (B z).carrier) :
    comparison (batch r k B t) x y w := by
  intro a ha hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  refine h z (Finset.mem_toList.mp hz) ?_
  rcases hw with hx | hy
  · linarith only [spread_active B hr hx,hr]
  apply (norm_sub_le_norm_sub_add_norm_sub x y z).trans_lt
  rw [norm_sub_rev x y]
  linarith only [hd,spread_active B hr hy]

theorem batch_square (hr : 0 < r) (hp : PackingBound r N t)
    (hs : (k-m)^2+8*N*δ^2 ≤ (k-m')^2) (hm : m' ≤ k)
    (hl : L ≤ k) (hi : Increment L m x y u v)
    (hx : comparison (batch r k B t) x y z) (hy : comparison (batch r k B t) y x w)
    (hu : ‖u-z‖ ≤ δ*r) (hv : ‖v-w‖ ≤ δ*r) :
    Increment k m' x y (run (batch r k B t) x u) (run (batch r k B t) y v) := by
  have hk (a) (ha : a ∈ batch r k B t) : a.slope = k := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    rfl
  unfold Increment
  apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hm) (norm_nonneg _))
  apply (run_square hk hx hy hu hv).trans
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hi.raise hl) 2
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (batch_bound B k hr hp x y) (by norm_num : (0:ℝ) ≤ 4))
    (sq_nonneg (δ*r))
  refine (add_le_add h₁ h₂).trans ?_
  rw [mul_pow (k-m),mul_pow (k-m')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  apply le_of_eq
  field_simp
  ring

def FitsFive (K : E → Set E) (S : Set E) (r k δ : ℝ) (U : E → E) : Prop :=
  ∀ x ∈ S, ∃ w, ‖U x-w‖ ≤ δ*r ∧ ∀ y ∈ S, ‖y-x‖ < 5*r → k • (y-x)+w ∈ K y

theorem FitsFive.fits (h : FitsFive K S r k δ U) (hr : 0 < r) : Fits K S r k δ U := by
  intro x hx
  obtain ⟨w,hw,he⟩ := h x hx
  exact ⟨_,hw,fun y hy hd => he y hy (by linarith only [hd,hr])⟩

variable [CompleteSpace E]

theorem correct (h : FitsFive K S r k δ U)
    (hc : ∀ x ∈ S, IsClosed (K x)) (hv : ∀ x ∈ S, Convex ℝ (K x))
    (hr : 0 < r) (hp : PackingBound r N t) (ht : (t : Set E) ⊆ S)
    (hn : ∀ x ∈ S, ∃ z ∈ t, ‖x-z‖ ≤ r)
    (hS : Convex ℝ S) (hs : (k-m)^2+8*N*δ^2 ≤ (k-m')^2)
    (hm : m' ≤ k) (hl : L ≤ k)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Increment L m x y (U x) (U y)) :
    ∃ V : E → E, (∀ x ∈ S, V x ∈ K x ∧ ‖V x-U x‖ ≤ 2*(δ*r)) ∧
      ∀ x ∈ S, ∀ y ∈ S, Increment k m' x y (V x) (V y) := by
  let B (z : E) : Body E :=
    ⟨_,(h.fits hr).nonempty z,(window_closed hc r k z).isComplete,window_convex hv r k z⟩
  let p := batch r k B t
  have hab (x : E) (hx : x ∈ S) (y : E) (hd : ‖y-x‖ ≤ r) :
      ∃ w, comparison p x y w ∧ ‖U x-w‖ ≤ δ*r := by
    obtain ⟨w,hw,he⟩ := h x hx
    refine ⟨w,batch_comparison hr hd ?_,hw⟩
    intro z _ hz _ q hq hq'
    rw [show k • (q-z)+(w-k • (x-z)) = k • (q-x)+w by module]
    exact he _ hq ((norm_sub_le_norm_sub_add_norm_sub q z x).trans_lt (by
      rw [norm_sub_rev z x]
      linarith only [hq',hz]))
  refine ⟨fun x => run p x (U x),?_,Increment.of_short hS hr ?_⟩
  · intro x hx
    obtain ⟨w,ha,hw⟩ := hab x hx x (by simpa using hr.le)
    have hz : active p x w := fun a ha' hw' => ha a ha' (.inl hw')
    exact ⟨batch_mem hr (hv _ hx) (fun _ hz hd _ => window_target (ht hz) hx hd)
      (hn _ hx) _,(active_move hz _).trans (mul_le_mul_of_nonneg_left hw zero_le_two)⟩
  intro x hx y hy hd
  obtain ⟨_,ha,hw⟩ := hab x hx y hd
  obtain ⟨_,hb,hz⟩ := hab y hy x (by rwa [norm_sub_rev])
  exact batch_square hr hp hs hm hl (hi x hx y hy) ha hb hw hz

end UniqueCFT.Rigidity.Velocity.Pass
end
