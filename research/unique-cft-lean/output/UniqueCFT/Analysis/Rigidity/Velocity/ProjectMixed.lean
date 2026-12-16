module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectFamily
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectWindow
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Different points may require different affine slopes. It
suffices to cover the slopes by a finite set, independently of
the number of points. Only one affine fit is needed per point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {x y : E} {L M m r δ : ℝ} {U : E → E} {t s : Finset E}
    {S : Set E} {K : E → Set E} {G : Finset ℝ}

def Mixed (K : E → Set E) (S : Set E) (r : ℝ) (G : Finset ℝ) (δ : ℝ) (U : E → E) : Prop :=
  ∀ x ∈ S, ∃ k ∈ G, ∃ w, ‖U x-w‖ ≤ δ*r ∧ ∀ y ∈ S, ‖y-x‖ < 4*r → k • (y-x)+w ∈ K y

theorem overlap (p : E × ℝ → Pass E) (ht : PackingBound r N t)
    {a : Finset (E × ℝ)} (ha : a ⊆ t ×ˢ G)
    (hb : ∀ i ∈ a, ∀ x, 0 < (p i).weight x → ‖x-i.1‖ < 2*r) (x y : E) :
    (activePair p a x y).card ≤ (N+N)*G.card := by
  let f (x : E) := t.filter fun z => ‖x-z‖ < 2*r
  have hh : activePair p a x y ⊆ (f x ∪ f y) ×ˢ G := by
    intro i hi
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
    obtain ⟨hz,hk⟩ := Finset.mem_product.mp (ha hi)
    refine Finset.mem_product.mpr ⟨?_,hk⟩
    rcases hc with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hb i hi x h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hb i hi y h⟩)
  refine (Finset.card_le_card hh).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans (Nat.add_le_add (ht x) (ht y)))

variable [CompleteSpace E]

theorem Mixed.adjust (h : Mixed K S r G δ U) (hc : ∀ x ∈ S, IsClosed (K x))
    (hv : ∀ x ∈ S, Convex ℝ (K x)) (hr : 0 < r) (hp : PackingBound r N t)
    (ht : (t : Set E) ⊆ S) (hn : ∀ x ∈ S, ∃ z ∈ t, ‖x-z‖ ≤ r)
    (hd : 0 ≤ δ) (hl : L ≤ M) (hg : ∀ k ∈ G, k ∈ Icc L M)
    (hi : ∀ x ∈ S, ∀ y ∈ S, Increment L m x y (U x) (U y)) :
    ∃ V : E → E, (∀ x ∈ S, V x ∈ K x) ∧
      (∀ x ∈ S, ‖V x-U x‖ ≤ 3^((N+N)*G.card)*(δ*r)-δ*r) ∧
      ∀ x ∈ S, ∀ y ∈ S, Increment M (m-3^((N+N)*G.card)*δ) x y (V x) (V y) := by
  let a := (t ×ˢ G).filter fun i => (window K S r i.2 i.1).Nonempty
  have ha : a ⊆ t ×ˢ G := Finset.filter_subset _ _
  let B (i : E × ℝ) : Body E :=
    if he : (window K S r i.2 i.1).Nonempty then
      ⟨_,he,(window_closed hc r i.2 i.1).isComplete,window_convex hv r i.2 i.1⟩
    else ⟨Set.univ,Set.univ_nonempty,isClosed_univ.isComplete,convex_univ⟩
  let p (i : E × ℝ) : Pass E := ⟨B i,i.1,i.2,cutoff i.1 r r,cutoff_mem _ _ _⟩
  have hb (i) (hi : i ∈ a) : (p i).ball.carrier = window K S r i.2 i.1 := by
    change (B i).carrier = _
    rw [show B i = _ from dite_eq_left (Finset.mem_filter.mp hi).2]
  have he (i) (_ : i ∈ a) (x : E) (hx : 0 < (p i).weight x) : ‖x-i.1‖ < 2*r := by
    by_contra! h'
    rw [two_mul] at h'
    exact hx.ne' (cutoff_zero hr h')
  have hw (i) (_ : i ∈ a) (x : E) (_ : x ∈ S) (y : E) (_ : y ∈ S) :
      |(p i).weight y-(p i).weight x| ≤ r⁻¹*‖y-x‖ := by
    rw [inv_mul_eq_div]
    exact cutoff_diff _ _ hr _ _
  have hf (i) (hi : i ∈ a) (x) (hx : x ∈ S) : (p i).feeds x (K x) := by
    intro h' v hv
    rw [hb i hi] at hv
    exact window_target (ht (Finset.mem_product.mp (ha hi)).1) hx (he i hi x h') hv
  have hh (x) (hx : x ∈ S) : ∃ i ∈ a, (p i).reaches x (U x) (δ*r) := by
    obtain ⟨k,hk,w,h₀,h₁⟩ := h _ hx
    obtain ⟨z,hz,h₂⟩ := hn _ hx
    have h₃ := fits_window h₁ (z := z) (by linarith only [hr,h₂])
    have h₄ : (z,k) ∈ a := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hz,hk⟩,_,h₃⟩
    refine ⟨_,h₄,cutoff_one hr h₂,w,?_,(norm_sub_rev _ _).trans_le h₀⟩
    rw [hb _ h₄]
    exact h₃
  have hs (i) (hi : i ∈ a) : L ≤ (p i).slope ∧ (p i).slope ≤ M :=
    hg _ (Finset.mem_product.mp (ha hi)).2
  have h₀ := adjust_overlap p a (inv_nonneg.mpr hr.le) (mul_nonneg hd hr.le)
    hv hi hl hs hw hf hh (fun x _ y _ => overlap p hp ha he x y)
  rwa [show (3:ℝ)^((N+N)*G.card)*(δ*r)*r⁻¹ = 3^((N+N)*G.card)*δ by
    rw [mul_assoc,mul_inv_cancel_right₀ hr.ne']] at h₀

theorem Mixed.improve (h : Mixed K s r G δ U) (hc : ∀ x ∈ s, IsClosed (K x))
    (hv : ∀ x ∈ s, Convex ℝ (K x)) (hr : 0 < r)
    (hp : ∀ t : Finset E, Net.Apart r t → PackingBound r N t)
    (hd : 0 ≤ δ) (hl : L ≤ M) (hg : ∀ k ∈ G, k ∈ Icc L M)
    (hi : ∀ x ∈ s, ∀ y ∈ s, Increment L m x y (U x) (U y)) :
    ∃ V : E → E, (∀ x ∈ s, V x ∈ K x) ∧
      (∀ x ∈ s, ‖V x-U x‖ ≤ 3^((N+N)*G.card)*(δ*r)-δ*r) ∧
      ∀ x ∈ s, ∀ y ∈ s, Increment M (m-3^((N+N)*G.card)*δ) x y (V x) (V y) := by
  obtain ⟨t,ht,ha,hn⟩ := Net.thin s hr
  exact h.adjust hc hv hr (hp t ha) ht hn hd hl hg hi

end UniqueCFT.Rigidity.Velocity.Pass
end
