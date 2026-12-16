module

public import UniqueCFT.Entropy.Loop.Measured

/-! A rolling disk with a shrinking terminal enlargement.  The earlier
disks retain their original radius.  For each nonterminal time a small
advance of the fixed-radius history is covered by the old terminal disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Metric Real Set

/-- Enlarged terminal radius in lattice units, parametrized by angle. -/
def radius (d r κ b t : ℝ) := r + κ*d*(b-t)

/-- The physical arc starts at angle a. The enlargement disappears at b. -/
def body (d r κ a b t : ℝ) : Set ℂ :=
  region d r a t ∪ ball (orbit d t) (radius d r κ b t)

variable {d r κ a b s t ρ : ℝ} {P : Set ℂ}

theorem body_window (d r κ a b t : ℝ) : Window (body d r κ a b t) :=
  (window _ _ _ _).union (window_ball _ _)

theorem radius_ge (hd : 0 < d) (hk : 0 ≤ κ) (ht : t ≤ b) :
    r ≤ radius d r κ b t :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg hk hd.le) (sub_nonneg.mpr ht))

theorem radius_anti (hd : 0 < d) (hk : 0 ≤ κ) (hst : s ≤ t) :
    radius d r κ b t ≤ radius d r κ b s :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hst _) (mul_nonneg hk hd.le))

theorem radius_sub (d r κ b s t : ℝ) :
    radius d r κ b s - radius d r κ b t = κ*d*(t-s) := by
  unfold radius
  ring

theorem initial (ht : a ≤ t) : ball (orbit d a) r ⊆ body d r κ a b t :=
  fun _ hz => Or.inl (mem.mpr ⟨a, ⟨le_rfl, ht⟩, hz⟩)

theorem finish (hab : a ≤ b) : body d r κ a b b = region d r a b := by
  simp only [body, radius, sub_self, mul_zero, add_zero]
  exact union_eq_self_of_subset_right fun _ hz => mem.mpr ⟨b, ⟨hab, le_rfl⟩, hz⟩

theorem region_le {x y : ℝ} (h : r ≤ ρ) : region d r x y ⊆ region d ρ x y := by
  intro z hz
  obtain ⟨θ, hθ, ht⟩ := mem.mp hz
  exact mem.mpr ⟨θ, hθ, ht.trans_le h⟩

theorem past_le (ha : 0 ≤ a) (hs : a ≤ s) (hr : r ≤ ρ) (hp : P ⊆ region d r 0 a) :
    region d r a s ∪ ball (orbit d s) ρ ∪ P ⊆ region d ρ 0 s := by
  refine union_subset (union_subset ((mono ha le_rfl).trans (region_le hr)) ?_)
    (hp.trans ((mono le_rfl hs).trans (region_le hr)))
  exact fun _ hz => mem.mpr ⟨s, ⟨ha.trans hs, le_rfl⟩, hz⟩

theorem body_le (hd : 0 < d) (hk : 0 ≤ κ) (ha : 0 ≤ a) (hs : a ≤ s) (hb : s ≤ b)
    (hp : P ⊆ region d r 0 a) :
    body d r κ a b s ∪ P ⊆ region d (radius d r κ b s) 0 s :=
  past_le ha hs (radius_ge hd hk hb) hp

/-- For a short step, the original-radius extension is already present. -/
theorem buried (hd : 0 < d) (he : d * (t-s) ≤ radius d r κ b s - r) :
    region d r a t ⊆ body d r κ a b s := by
  intro z hz
  obtain ⟨θ, hθ, ht⟩ := mem.mp hz
  rcases le_total θ s with hu | hu
  · exact Or.inl (mem.mpr ⟨θ, ⟨hθ.1, hu⟩, ht⟩)
  have hx := (orbit_dist hd hu).trans
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right hθ.2 s) hd.le).trans he)
  rw [dist_comm] at hx
  exact Or.inr (mem_ball.mpr (by linarith only [ht, hx, dist_triangle z (orbit d θ) (orbit d s)]))

theorem fresh (hd : 0 < d) (he : d * (t-s) ≤ radius d r κ b s - r) :
    body d r κ a b t \ body d r κ a b s ⊆
      ball (orbit d t) (radius d r κ b t) \ ball (orbit d s) (radius d r κ b s) := by
  rintro z ⟨hz, hn⟩
  exact ⟨hz.resolve_left (mt (@buried d r κ a b s t hd he z) hn),
    fun h => hn (Or.inr h)⟩

theorem new_layer (g : Gap d ρ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ π/2) :
    ball (orbit d t) ρ \ ball (orbit d s) ρ ⊆ layer d ρ s t := by
  rintro z ⟨hz, hn⟩
  refine ⟨mem.mpr ⟨t, ⟨hs.trans hst, le_rfl⟩, hz⟩, ?_⟩
  intro hp
  obtain ⟨θ, hθ, hh⟩ := mem.mp hp
  exact hn (g.intermediate (by linarith [hθ.1, pi_pos]) hh hz ⟨hθ.2, hst⟩)

theorem layer_le (hd : 0 < d) (hk : 0 ≤ κ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ π/2)
    (g : Gap d (radius d r κ b s)) (he : d * (t-s) ≤ radius d r κ b s - r) :
    body d r κ a b t \ body d r κ a b s ⊆ layer d (radius d r κ b s) s t :=
  (fresh hd he).trans ((sdiff_subset_sdiff_left (ball_subset_ball (radius_anti hd hk hst))).trans
    (new_layer g hs hst ht))

end UniqueCFT.Entropy.Sweep.Roll
end
