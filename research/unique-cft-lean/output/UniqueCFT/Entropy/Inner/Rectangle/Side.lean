module

public import UniqueCFT.Entropy.Inner.Rectangle.Cap
public import UniqueCFT.Entropy.Inner.Rectangle.Charge
import Mathlib.Tactic.Linarith

/-! The shoulders of the opening isolate the middle portion of each
outer wing. A guard may be charged in one large box. Each individual
cut uses its own much thinner box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open Set

variable {s : ℝ} {i j : Bool} {z : ℂ}

theorem wing_bound (h : z ∈ wing s i) : axis i z.re < 5000*s :=
  (axis_le _ _).trans_lt h.1.1

theorem opposite (h : z ∈ wing s (!i)) : axis i z.re < 0 := by
  have ht := h.2.2.2
  rw [axis_neg] at ht
  exact neg_pos.mp ht

theorem wing_disjoint (s : ℝ) : Disjoint (wing s false) (wing s true) :=
  Set.disjoint_left.mpr fun _ h k => h.2.2.2.not_ge (opposite (i := false) k).le

theorem wing_joint (s : ℝ) (i : Bool) : Disjoint (wing s i) (joint s) :=
  Set.disjoint_left.mpr fun _ h => h.2.2.1

theorem guard_disjoint (hs : 0 < s) : Disjoint (guard s false) (guard s true) := by
  refine Set.disjoint_left.mpr fun z h k => ?_
  have hh : 29*s ≤ -z.re := h.2.1
  have hk : 29*s ≤ z.re := k.2.1
  linarith only [hs,hh,hk]

theorem opposite_bound (hs : 0 < s) (h : z ∈ wing s (!i) ∪ joint s) : axis i z.re < 10*s := by
  rcases h with ho|hj
  · linarith only [opposite ho,hs]
  · exact (axis_le i z.re).trans_lt (joint_bounds hs hj).1

theorem guard_exterior (hs : 0 < s) (i : Bool) :
    guard s i ⊆ (wing s false ∪ wing s true ∪ joint s)ᶜ := by
  intro z hz h
  have hn : z ∉ wing s (!i) ∪ joint s := fun hh => by
    linarith only [opposite_bound hs hh,hs,hz.2.1]
  have hw := hz.1
  cases i <;> simp only [Bool.not_true,Bool.not_false,mem_union] at hn hw h <;> tauto

theorem band_keep (s : ℝ) (i j : Bool) : band s i j ⊆ keep s i :=
  fun _ h => ⟨h.1,Or.inr (h.2.2.1.trans (axis_le _ _))⟩

theorem guard_in (h : z ∈ guard s i) : InBox s i true 29 5001 (-985) 985 z := by
  obtain ⟨hl,hr⟩ := abs_le.mp h.2.2.2.2
  exact ⟨h.2.1,h.2.2.1,by simpa only [neg_mul,axis,ite_true] using hl,hr⟩

theorem guard_away (hs : 0 < s) (h : z ∈ wing s (!i) ∪ joint s) :
    AwayBox s i true 29 5001 (-985) 985 z := by
  intro hlo _ _ _
  linarith only [hs,hlo,opposite_bound hs h]

theorem band_in (h : z ∈ band s i j) : InBox s i j 30 5000 982 984 z :=
  ⟨h.2.1,(wing_bound h.1).le,h.2.2⟩

theorem band_away (hs : 0 < s) (h : z ∈ (guard s i ∪ wing s i)ᶜ) :
    AwayBox s i j 30 5000 982 984 z := by
  intro x₁ x₂ y₁ y₂
  have hy : axis j z.im = |z.im| := axis_pos (by linarith only [hs,y₁])
  rw [hy] at y₁ y₂
  exact h (Or.inl ⟨fun hw => h (Or.inr hw),by linarith,by linarith,by linarith,by linarith⟩)

theorem beyond (h : z ∈ wing s i) (hx : 10*s < axis i z.re) (hy : |z.im| ≤ 986*s) :
    30*s < axis i z.re := by
  have he := axis_pos h.2.2.2
  by_contra! hn
  exact h.2.1 ⟨he ▸ hn,hy,fun hl => (hx.not_ge (he.trans_le hl)).elim⟩

theorem far_in (h : z ∈ wing s i \ keep s i) : InBox s i true 30 5000 (-982) 982 z := by
  have hx : 10*s < axis i z.re := lt_of_not_ge fun h' => h.2 ⟨h.1,Or.inl h'⟩
  have hy : |z.im| < 982*s := lt_of_not_ge fun h' => h.2 ⟨h.1,Or.inr h'⟩
  have hh := abs_nonneg z.im
  have hb := beyond h.1 hx (by linarith)
  obtain ⟨hl,hr⟩ := abs_lt.mp hy
  exact ⟨hb.le,(wing_bound h.1).le,by simpa only [neg_mul,axis,ite_true] using hl.le,hr.le⟩

theorem far_away (hs : 0 < s)
    (h : z ∈ (keep s i \ (band s i true ∪ band s i false)) ∪ wing s (!i) ∪ joint s) :
    AwayBox s i true 30 5000 (-982) 982 z := by
  intro x₁ _ y₁ y₂
  have hx : 10*s < axis i z.re := by linarith only [hs,x₁]
  have hy : |z.im| ≤ 983*s := by
    change _ < z.im at y₁
    change z.im < _ at y₂
    rw [abs_le]
    constructor <;> linarith only [y₁,y₂]
  rw [union_assoc] at h
  rcases h with hk|ho
  · have h₁ := hk.1.2.resolve_left hx.not_ge
    have h₂ := beyond hk.1.1 hx (by linarith only [hs,hy])
    have hb (j : Bool) (he : axis j z.im = |z.im|) : z ∈ band s i j :=
      ⟨hk.1.1,h₂.le,h₁.trans_eq he.symm,by linarith only [hs,hy,he]⟩
    exact hk.2 ((axis_choice z.im).imp (hb true) (hb false))
  · exact hx.not_ge (opposite_bound hs ho).le

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
