module

public import UniqueCFT.Entropy.Repair.Warp.Order
public import UniqueCFT.Entropy.Repair.FreeWindow
import Mathlib.Tactic.Linarith

/-! A single observation disk controls the discarded exterior
uniformly in the two contact parameters. Enlarging the observation
inside its cutoff follows directly from the exterior inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor
open BackPlace (Controls)

variable {g : Bend} {β b ρ N L : ℝ} {A X T : Set ℂ} {S : Finset Site → ℝ}

theorem exterior_mono (he : ExteriorMonotone S) (ha : Window A) (hx : Window X) (ht : Window T)
    (hi : A ⊆ X) (hu : X ⊆ T) : exteriorCost S A T ≤ exteriorCost S X T := by
  have h := mutualCost_le_exteriorCost he (hx.sdiff ha) (ht.sdiff hx) (hx.sdiff ha) hx
    Subset.rfl sdiff_subset disjoint_sdiff_left
  have h₁ : X \ (X \ A) = A := by ext z; simp only [mem_sdiff]; grind
  have h₂ : X \ A ∪ T \ X = T \ A := by ext z; simp only [mem_sdiff,mem_union]; grind
  rw [mutualCost,exteriorCost,h₁,h₂] at h
  rw [exteriorCost,exteriorCost]
  linarith only [h]

def rest (g : Bend) (b ρ L : ℝ) :=
  ball (0:ℂ) L \ (active g ∪ first g ∪ last g ρ ∪ keep g b ρ)

theorem rest_window (h : Controls g β b ρ) (L : ℝ) : Window (rest g b ρ L) :=
  (window_ball _ _).sdiff ((((active_window g).union (first_window g)).union
    (last_window h)).union (window_keep h))

theorem rest_free (g : Bend) (b ρ L : ℝ) : rest g b ρ L ⊆ free g ρ \ keep g b ρ :=
  fun _ hz => ⟨fun hm => hz.2 (Or.inl hm),fun hm => hz.2 (Or.inr hm)⟩

theorem keep_bound (g : Bend) (b ρ : ℝ) : keep g b ρ ⊆ ball 0 10 :=
  inter_subset_right.trans inter_subset_right

theorem observation (g : Bend) (b ρ : ℝ) :
    first g ∪ active g ∪ keep g b ρ ⊆ ball 0 12 :=
  union_subset ((union_subset (first_bound g) (active_bound g)).trans
    (ball_subset_ball (by norm_num))) ((keep_bound g b ρ).trans (ball_subset_ball (by norm_num)))

theorem partition (h : Controls g β b ρ) (hi : ball (0:ℂ) 12 ⊆ ball 0 L) :
    ball (0:ℂ) L \ (first g ∪ keep g b ρ) = last g ρ ∪ active g ∪ rest g b ρ L ∧
    ball (0:ℂ) L \ (first g ∪ active g ∪ keep g b ρ) = last g ρ ∪ rest g b ρ L := by
  obtain ⟨hab,had,hbd⟩ := separated h
  have ha := (active_bound g).trans ((ball_subset_ball (by norm_num)).trans hi)
  have hd := (last_bound h).trans ((ball_subset_ball (by norm_num)).trans hi)
  have hk : keep g b ρ ⊆ (active g ∪ first g ∪ last g ρ)ᶜ := inter_subset_left
  constructor <;> ext z <;> simp only [rest,mem_sdiff,mem_union] <;> grind

theorem truncate (h : Controls g β b ρ) (hi : ball (0:ℂ) 12 ⊆ ball 0 L)
    (he : ExteriorMonotone S) (h₀ : S ∅ = 0) (hn : 0 < N) :
    exchange S (magnify N (active g)) (magnify N (first g)) (magnify N (last g ρ)) ≤
      Curve.reading S N (first g) (active g) (keep g b ρ) +
        Curve.reading S N (last g ρ) (active g) (rest g b ρ L) +
        exteriorCost S (magnify N (ball 0 12)) (magnify N (ball 0 L)) := by
  obtain ⟨hu,hk⟩ := partition h hi
  have hh : first g ∪ keep g b ρ ⊆ ball 0 L :=
    (union_subset_union subset_union_left Subset.rfl).trans ((observation g b ρ).trans hi)
  refine (Splice.truncated he h₀ hn (active_window g) (first_window g) (last_window h)
    (window_keep h) (rest_window h L) (window_ball _ _) hh hu hk).trans ?_
  exact add_le_add le_rfl (exterior_mono he
    ((((first_window g).union (active_window g)).union (window_keep h)).magnify hn)
    ((window_ball _ _).magnify hn) ((window_ball _ _).magnify hn)
    (image_mono (observation g b ρ)) (image_mono hi))

end UniqueCFT.Entropy.Repair.Warp
end
