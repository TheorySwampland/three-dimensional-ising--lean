module

public import UniqueCFT.Selection.Landing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! A nonempty subset of the stable states need only have one
neighborhood in which confined paths have equal limiting endpoints
in that subset. The chosen point can depend on the subset. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology Classical

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G A : Set X}

def HereditaryRigidity (Y : ℝ → X) (G : Set X) : Prop :=
  ∀ A ⊆ G, A.Nonempty → ∃ x ∈ A, ∃ U ∈ 𝓝 x, EndpointRigid Y A U

theorem LocalRigidity.hereditary (h : LocalRigidity Y G) : HereditaryRigidity Y G := by
  intro A hA hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨U,hU,h⟩ := h _ (hA hx)
  exact ⟨x,hx,U,hU,fun a b x y hx hy => h a b x y (hA hx) (hA hy)⟩

theorem StableOn.discrete_ball (hs : StableOn Y G) {x : X} (hx : x ∈ G)
    {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, dist (Y n) x < d →
      ∀ t ∈ Icc (n:ℝ) (n+1), Y t ∈ U := by
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  by_contra h
  have bad (j : ℕ) : ∃ (n : ℕ) (t : ℝ), j ≤ n ∧ dist (Y n) x < d j ∧
      t ∈ Icc (n:ℝ) (n+1) ∧ Y t ∉ U := by
    by_contra! hh
    exact h ⟨d j,hd j,eventually_atTop.mpr ⟨j,fun n hn h' t ht => hh n t hn h' ht⟩⟩
  choose p t hp hd' hb he using bad
  have hh : Tendsto (fun j => Y (p j)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun j => (hd' j).le) ht)
  have hl := hs.forward_unit (s := t) (tendsto_atTop_mono hp tendsto_id) (.of_forall hb) hx hh
  obtain ⟨j,hj⟩ := (hl.eventually hu).exists
  exact he j hj

theorem HereditaryRigidity.discrete (h : HereditaryRigidity Y G) (hs : StableOn Y G)
    (hA : A ⊆ G) (hne : A.Nonempty) :
    ∃ x ∈ A, ∃ d > 0, UnmarkedRigid Y A (fun n => d ≤ dist (Y n) x) := by
  obtain ⟨x,hx,U,hU,hr⟩ := h _ hA hne
  obtain ⟨d,hd,h⟩ := hs.discrete_ball (hA hx) hU
  refine ⟨x,hx,d,hd,?_⟩
  intro p q x' y hx' hy hp hseg h₁ h₂
  refine hr (fun j => p j) (fun j => q j) x' y hx' hy (tendsto_natCast_atTop_atTop.comp hp)
    ?_ h₁ h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [hseg,hp.eventually (eventually_ge_atTop N)] with j hj hn
  refine ⟨Nat.cast_le.mpr hj.1,?_⟩
  intro t ht
  have h0 := (Nat.cast_nonneg _).trans ht.1
  have hl := Nat.le_floor ht.1
  have hu : ⌊t⌋₊ ≤ q j := Nat.cast_le.mp ((Nat.floor_le h0).trans ht.2)
  exact hN _ (hn.trans hl) (lt_of_not_ge (hj.2 _ hl hu)) t
    ⟨Nat.floor_le h0,(Nat.lt_floor_add_one t).le⟩

theorem UnmarkedRigid.either {V : ℕ → Prop} (h : UnmarkedRigid Y A V)
    {a b : ℕ → ℕ} {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hseg : ∀ᶠ j in atTop, ∀ m : ℕ, min (a j) (b j) ≤ m → m ≤ max (a j) (b j) → ¬ V m)
    (h₁ : Tendsto (fun j => Y (a j)) atTop (𝓝 x))
    (h₂ : Tendsto (fun j => Y (b j)) atTop (𝓝 y)) : x = y := by
  by_cases hh : ∃ᶠ j in atTop, a j ≤ b j
  · obtain ⟨k,hk,hk'⟩ := exists_seq_forall_of_frequently hh
    refine h (a ∘ k) (b ∘ k) x y hx hy (ha.comp hk) ?_ (h₁.comp hk) (h₂.comp hk)
    filter_upwards [hk.eventually hseg] with j hj
    rw [min_eq_left (hk' j),max_eq_right (hk' j)] at hj
    exact ⟨hk' j,hj⟩
  refine (h b a y x hy hx hb ?_ h₂ h₁).symm
  filter_upwards [not_frequently.mp hh,hseg] with j hj h'
  have he := le_of_not_ge hj
  rw [min_eq_right he,max_eq_left he] at h'
  exact ⟨he,h'⟩

end UniqueCFT.Selection
