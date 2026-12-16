module

public import UniqueCFT.Entropy.Repair.Join.Adjacent
public import UniqueCFT.Entropy.Repair.Join.Arc

/-! The opposite tangent disk at the root of each directed half
arc. At the internal contacts the adjacent signed arc supplies the
whole disk, so the horizontal restriction is needed only at the two
ends of the repair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Sweep.Anchor Set Metric Real

def Right (j : Half) : Prop := ∀ {G : CapGraph} {N R r a : ℝ},
  Patch G (N*R) (N*r) a → 0 < N → 0 < R → 0 < r → Ordered a →
  ∀ z : ℂ, 0 ≤ z.re → dist (-z) (pole (N*j.other R r)) < N*j.other R r →
    z ∉ localSide G.body N (j.vertex R r a) (angle (j.start a)) (j.signed R r) j.dir

variable {G : CapGraph} {p u v : Plane} {s t δ N a : ℝ} {z : ℂ}

private theorem opposite_support (hn : 0 < N) (hδ : δ = -1 ∨ δ = 1)
    (hp : 0 < s ∧ t < 0 ∨ s < 0 ∧ 0 < t)
    (hu : normal (angle u) = u) (ht : Supports G.body (N • p) u (N*t))
    (hd : dist (-z) (pole (N*|t|)) < N*|t|) :
    z ∉ localSide G.body N p (angle u) s δ := by
  have ht' : t ≠ 0 := hp.elim (fun h => h.2.ne) (fun h => h.2.ne')
  have hδ' : -δ = -1 ∨ -δ = 1 := by rcases hδ with rfl|rfl <;> simp
  have hh := branch_support hn ht' hδ' hu ht (mem_ball.mpr hd)
  have he : frame N p (angle u) t (-δ) (-z) = frame N p (angle u) s δ z := by
    have hf : face t (-δ) (-z) = face s δ z := by
      rcases hp with ⟨hs,ht⟩|⟨hs,ht⟩ <;>
        apply Complex.ext <;> simp [face,sign_of_pos,sign_of_neg,hs,ht]
    rw [frame,frame,hf]
  rw [localSide,mem_preimage,he] at hh
  rw [localSide,mem_preimage]
  rcases hp with ⟨hs,ht⟩|⟨hs,ht⟩
  · simpa only [side,ite_eq_left hs,ite_eq_right ht.not_gt,mem_compl_iff] using hh
  simpa only [side,ite_eq_left ht,ite_eq_right hs.not_gt,mem_compl_iff,not_not] using hh

private theorem next_head (h : SignedArc G N p u v t a) (hn : 0 < N)
    (hp : 0 < s ∧ t < 0 ∨ s < 0 ∧ 0 < t)
    (hd : dist (-z) (pole (N*|t|)) < N*|t|) :
    z ∉ localSide G.body N p (angle u) s (-1) :=
  opposite_support hn (.inl rfl) hp h.trace.start h.support hd

private theorem previous_tail (h : SignedArc G N p u v t a) (hn : 0 < N)
    (hp : 0 < s ∧ t < 0 ∨ s < 0 ∧ 0 < t)
    (hd : dist (-z) (pole (N*|t|)) < N*|t|) :
    z ∉ localSide G.body N (arcEnd p u v t) (angle v) s 1 :=
  opposite_support hn (.inr rfl) hp h.trace.finish (scaled_reanchor N h.support v) hd

theorem arc₀_right : Right arc₀ := by
  intro G N R r a hp hn hR hr _ z hx hd
  exact start_avoid hp hn hR hr z hx hd

theorem back₀_right : Right back₀ := by
  intro G N R r a hp hn hR hr ho z _ hd
  exact next_head (signed₁ hp ho) hn (.inl ⟨hr,neg_lt_zero.mpr hR⟩)
    (by rw [abs_neg,abs_of_pos hR]; exact hd)

theorem arc₁_right : Right arc₁ := by
  intro G N R r a hp hn hR hr ho z _ hd
  exact previous_tail (signed₀ hp ho) hn (.inr ⟨neg_lt_zero.mpr hR,hr⟩)
    (by rw [abs_of_pos hr]; exact hd)

theorem back₁_right : Right back₁ := by
  intro G N R r a hp hn hR hr ho z _ hd
  exact next_head (signed₂ hp ho) hn (.inr ⟨neg_lt_zero.mpr hR,hr⟩)
    (by rw [abs_of_pos hr]; exact hd)

theorem arc₂_right : Right arc₂ := by
  intro G N R r a hp hn hR hr ho z _ hd
  exact previous_tail (signed₁ hp ho) hn (.inl ⟨hr,neg_lt_zero.mpr hR⟩)
    (by rw [abs_neg,abs_of_pos hR]; exact hd)

theorem back₂_right : Right back₂ := by
  intro G N R r a hp hn hR hr ho z _ hd
  exact next_head (signed₃ hp ho) hn (.inl ⟨hr,neg_lt_zero.mpr hR⟩)
    (by rw [abs_neg,abs_of_pos hR]; exact hd)

theorem arc₃_right : Right arc₃ := by
  intro G N R r a hp hn hR hr ho z _ hd
  exact previous_tail (signed₂ hp ho) hn (.inr ⟨neg_lt_zero.mpr hR,hr⟩)
    (by rw [abs_of_pos hr]; exact hd)

theorem back₃_right : Right back₃ := by
  intro G N R r a hp hn hR hr _ z hx hd
  exact exit_avoid hp hn hR hr z hx hd

end UniqueCFT.Entropy.Repair.Join.Half
end
