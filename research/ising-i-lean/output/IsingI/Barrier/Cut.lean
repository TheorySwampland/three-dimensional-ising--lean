module

public import IsingI.Barrier.Basic

/-!
# The path formulation of separation

Use undirected adjacency induced by positive directed entries. Keeping
vertices of the separator as isolated vertices lets paths use the same
ambient type and detects overlapping sources by a path of length zero.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

variable {V : Type*} {J K : V → V → ℝ} {F G : Set V} {u v u' v' : V → ℝ}

/-- Surviving positive bonds after deletion of a set of vertices. -/
def bondOutside (J : V → V → ℝ) (F : Set V) (x y : V) : Prop :=
  x ∉ F ∧ y ∉ F ∧ (0 < J x y ∨ 0 < J y x)

/-- A cut witnesses separation exactly when no surviving path joins the
two supports. The backward direction takes the whole reachable set. -/
theorem separates_iff_no_path (hJ : ∀ i j, 0 ≤ J i j) :
    Separates J F u v ↔ ∀ x y, u x ≠ 0 → v y ≠ 0 →
      ¬ Relation.ReflTransGen (bondOutside J F) x y := by
  constructor
  · rintro ⟨S, hSu, hSv, hcut⟩ x y hx hy hpath
    apply hy
    apply hSv
    clear hy
    induction hpath with
    | refl =>
      by_contra hn
      exact hx (hSu _ hn)
    | @tail i j _ hij ih =>
      by_contra hj
      obtain ⟨hx', hy', hpos⟩ := hij
      obtain ⟨h1, h2⟩ := hcut i j ih hj hx' hy'
      exact hpos.elim (fun h => h.ne' h1) (fun h => h.ne' h2)
  intro h
  let S := {i | ∃ x, u x ≠ 0 ∧ Relation.ReflTransGen (bondOutside J F) x i}
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i hi
    by_contra hn
    exact hi ⟨i, hn, .refl⟩
  · rintro i ⟨x, hx, hxi⟩
    by_contra hn
    exact h x i hx hn hxi
  rintro i j ⟨x, hx, hxi⟩ hj hi' hj'
  have hnone : ¬ (0 < J i j ∨ 0 < J j i) :=
    fun hp => hj ⟨x, hx, hxi.tail ⟨hi', hj', hp⟩⟩
  exact ⟨le_antisymm (le_of_not_gt fun hp => hnone (.inl hp)) (hJ i j),
    le_antisymm (le_of_not_gt fun hp => hnone (.inr hp)) (hJ j i)⟩

theorem Separates.symm (hs : Separates J F u v) : Separates J F v u := by
  obtain ⟨S, hu, hv, hc⟩ := hs
  refine ⟨Sᶜ, fun i hi => hv i (by simpa using hi), fun i hi => hu i hi, ?_⟩
  intro i j hi hj hi' hj'
  exact (hc j i (by simpa using hj) hi hj' hi').symm

/-- The same cut works after decreasing couplings, enlarging the separator
and restricting the supports. -/
theorem Separates.mono (hs : Separates J F u v)
    (hK : 0 ≤ K) (hKJ : K ≤ J) (hFG : F ⊆ G)
    (hu : ∀ i, u i = 0 → u' i = 0) (hv : ∀ i, v i = 0 → v' i = 0) :
    Separates K G u' v' := by
  obtain ⟨S, hSu, hSv, hc⟩ := hs
  refine ⟨S, fun i hi => hu i (hSu i hi), fun i hi => hv i (hSv i hi), ?_⟩
  intro i j hi hj hi' hj'
  obtain ⟨h1, h2⟩ := hc i j hi hj (fun h => hi' (hFG h)) (fun h => hj' (hFG h))
  exact ⟨le_antisymm ((hKJ i j).trans_eq h1) (hK i j),
    le_antisymm ((hKJ j i).trans_eq h2) (hK j i)⟩

end IsingI.Barrier
