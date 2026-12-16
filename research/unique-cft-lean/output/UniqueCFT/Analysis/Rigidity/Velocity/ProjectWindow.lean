module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A single common slope on overlapping balls. Use the complete
intersection of the shifted constraints from a doubled ball. The
comparison at a point of the net then comes from one fit on its
fourfold ball, with no compatibility condition on inactive sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set Real
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z u v : E} {r k L m δ : ℝ} {t : Finset E} {N : ℕ}
    {K : E → Set E} {S : Set E} {U : E → E}

def window (K : E → Set E) (S : Set E) (r k : ℝ) (z : E) : Set E :=
  {w | z ∈ S → ∀ x ∈ S, ‖x-z‖ < 2*r → k • (x-z)+w ∈ K x}

theorem window_closed (hK : ∀ x ∈ S, IsClosed (K x)) (r k : ℝ) (z : E) :
    IsClosed (window K S r k z) := by
  simp only [window,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun hx =>
    isClosed_iInter fun _ => (hK x hx).preimage (continuous_const.add continuous_id')

theorem window_convex (hK : ∀ x ∈ S, Convex ℝ (K x)) (r k : ℝ) (z : E) :
    Convex ℝ (window K S r k z) := by
  intro u hu v hv a b ha hb he hz x hx h
  rw [show k • (x-z)+(a • u+b • v) = a • (k • (x-z)+u)+b • (k • (x-z)+v) by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]]
  exact hK x hx (hu hz _ hx h) (hv hz _ hx h) ha hb he

def Fits (K : E → Set E) (S : Set E) (r k δ : ℝ) (U : E → E) : Prop :=
  ∀ x ∈ S, ∃ w, ‖U x-w‖ ≤ δ*r ∧ ∀ y ∈ S, ‖y-x‖ < 4*r → k • (y-x)+w ∈ K y

theorem Fits.nonempty (h : Fits K S r k δ U) (z : E) : (window K S r k z).Nonempty := by
  by_cases hz : z ∈ S
  · obtain ⟨w,_,hw⟩ := h z hz
    exact ⟨w,fun _ x hx hd => hw _ hx (by linarith only [hd,norm_nonneg (x-z)])⟩
  exact ⟨0,fun hh => (hz hh).elim⟩

theorem fits_window (h : ∀ y ∈ S, ‖y-x‖ < 4*r → k • (y-x)+u ∈ K y)
    (hz : ‖x-z‖ < 2*r) : u-k • (x-z) ∈ window K S r k z := by
  intro _ y hy hd
  rw [show k • (y-z)+(u-k • (x-z)) = k • (y-x)+u by module]
  exact h _ hy ((norm_sub_le_norm_sub_add_norm_sub y z x).trans_lt (by
    rw [norm_sub_rev z]
    linarith only [hd,hz]))

theorem window_target (hz : z ∈ S) (hx : x ∈ S) (hd : ‖x-z‖ < 2*r)
    (hu : u-k • (x-z) ∈ window K S r k z) : u ∈ K x := by
  simpa only [add_sub_cancel] using hu hz x hx hd

variable [CompleteSpace E]

theorem Fits.adjust (h : Fits K S r k δ U) (hc : ∀ x ∈ S, IsClosed (K x))
    (hv : ∀ x ∈ S, Convex ℝ (K x))
    (hr : 0 < r) (hp : PackingBound r N t) (ht : (t : Set E) ⊆ S)
    (hn : ∀ x ∈ S, ∃ z ∈ t, ‖x-z‖ ≤ r)
    (hδ : 0 ≤ δ) (hl : L ≤ k)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Increment L m x y (U x) (U y)) :
    ∃ V : E → E, (∀ x ∈ S, V x ∈ K x ∧ ‖V x-U x‖ ≤ 2*(δ*r)) ∧
      ∀ x ∈ S, ∀ y ∈ S, Increment k (m-√(8*N)*δ) x y (V x) (V y) := by
  let B (z : E) : Body E :=
    ⟨_,h.nonempty z,(window_closed hc r k z).isComplete,window_convex hv r k z⟩
  let p := batch r k B t
  have hab (x : E) (hx : x ∈ S) : ∃ w, active p x w ∧ ‖U x-w‖ ≤ δ*r := by
    obtain ⟨w,hw,he⟩ := h x hx
    exact ⟨w,batch_active hr (fun _ _ hz => fits_window he hz),hw⟩
  refine ⟨fun x => run p x (U x),?_,?_⟩
  · intro x hx
    obtain ⟨w,ha,hw⟩ := hab x hx
    exact ⟨batch_mem hr (hv _ hx) (fun _ hz hd _ => window_target (ht hz) hx hd)
      (hn _ hx) _,(active_move ha _).trans (mul_le_mul_of_nonneg_left hw zero_le_two)⟩
  intro x hx y hy
  obtain ⟨_,ha,hw⟩ := hab x hx
  obtain ⟨_,hb,hz⟩ := hab y hy
  exact batch_increment hr hp hδ hl (hi x hx y hy) ha hb hw hz

theorem Fits.improve {s : Finset E} (h : Fits K s r k δ U)
    (hc : ∀ x ∈ s, IsClosed (K x)) (hv : ∀ x ∈ s, Convex ℝ (K x))
    (hr : 0 < r) (hp : ∀ t : Finset E, Net.Apart r t → PackingBound r N t)
    (hδ : 0 ≤ δ) (hl : L ≤ k)
    (hi : ∀ x ∈ s, ∀ y ∈ s, Increment L m x y (U x) (U y)) :
    ∃ V : E → E, (∀ x ∈ s, V x ∈ K x ∧ ‖V x-U x‖ ≤ 2*(δ*r)) ∧
      ∀ x ∈ s, ∀ y ∈ s, Increment k (m-√(8*N)*δ) x y (V x) (V y) := by
  obtain ⟨t,ht,ha,hn⟩ := Net.thin s hr
  exact h.adjust hc hv hr (hp t ha) ht hn hδ hl hi

end UniqueCFT.Rigidity.Velocity.Pass
end
