module

public import UniqueCFT.Lattice.Contact.Chart
import IsingI.Harnack.Separator
import IsingI.Barrier.Response
import IsingI.WireBound.Influence
import IsingI.WireBound.Absorb

/-! A one-source separator for an arbitrary ambient graph. The site
labels in the lattice window are the only geometric data used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open IsingI WireBound

variable {V : Type*} {J : V → V → ℝ} {a : Site → V} {o : Site} {d : ℕ}
    {h : V → ℝ} {x : V} {M u : ℝ}

private def interior (a : Site → V) (o : Site) (d : ℕ) : Set (V ⊕ Bool) :=
  {v | Sum.elim (fun x => ∃ i, latticeRadius (i - o) < d ∧ a i = x) (fun b => b = false) v}

private def boundary (a : Site → V) (o : Site) (d : ℕ) : Set (V ⊕ Bool) :=
  {v | Sum.elim (fun x => ∃ i, latticeRadius (i - o) = d ∧ a i = x) (fun _ : Bool => False) v}

private theorem exterior {v : V} (h₁ : Sum.inl v ∉ interior a o d)
    (h₂ : Sum.inl v ∉ boundary a o d) : Outside a o d v := by
  intro i hi he
  rcases hi.eq_or_lt with h | h
  · exact h₂ ⟨i, h, he⟩
  · exact h₁ ⟨i, h, he⟩

private theorem separates (H : Intact J a o d) (hs : Supported a o d h)
    (i j : V ⊕ Bool) (hi : i ∈ interior a o d) (hj : j ∉ interior a o d)
    (_hi' : i ∉ boundary a o d) (hj' : j ∉ boundary a o d) :
    join J h 0 i j = 0 ∧ join J h 0 j i = 0 := by
  rcases i with i | b
  · obtain ⟨z, hz, rfl⟩ := (show ∃ z, latticeRadius (z - o) < d ∧ a z = i from hi)
    rcases j with j | (_ | _)
    · exact H.disconnected z hz j (exterior hj hj')
    · exact False.elim (hj rfl)
    · exact ⟨rfl, rfl⟩
  · change b = false at hi
    subst b
    rcases j with j | b
    · exact ⟨rfl, hs j (exterior hj hj')⟩
    · exact ⟨rfl, rfl⟩

/-- A small positive leg on the separating sphere absorbs the
field-dependent correction to the exterior correlation. -/
theorem split_mean [Fintype V] (hJ : ∀ i j, 0 ≤ J i j)
    (H : Intact J a o d) (hx : Outside a o d x) (hh : 0 ≤ h) (hs : Supported a o d h)
    (hu : 0 < u) (hM : 0 ≤ M)
    (hl : ∀ i j, latticeRadius (i - o) = d → latticeRadius (j - o) = d →
      16 * u^2 ≤ correlation J 0 (a i) (a j))
    (ha : ∀ i, latticeRadius (i - o) = d → mean J h (a i) ≤ u)
    (hb : ∀ i, latticeRadius (i - o) = d → correlation J 0 x (a i) ≤ M) :
    u * mean J h x ≤ M := by
  have hr : Harnack.Response (V ⊕ Bool) := fun hK hf hg hsep => Barrier.response hK hf hg hsep
  have hm := mean_nonneg J hJ h hh x
  refine absorb_single hu hm ?_
  rw [← one_left J h x]
  refine Harnack.split_bound hr (join_nonneg hJ hh le_rfl)
    (F := boundary a o d) (a := .inr false) (b := .inl x) not_false ?_
    ⟨interior a o d, rfl, ?_, separates H hs⟩ (by positivity) hu.le ?_ ?_ ?_ ?_
  · rintro ⟨i, hi, he⟩
    exact hx i hi.le he
  · rintro ⟨i, hi, he⟩
    exact hx i hi.le he
  · rw [one_left]
    positivity
  · rintro (i | _) hi (j | _) hj
    · obtain ⟨p, hp, rfl⟩ := (show ∃ p, latticeRadius (p - o) = d ∧ a p = i from hi)
      obtain ⟨q, hq, rfl⟩ := (show ∃ q, latticeRadius (q - o) = d ∧ a q = j from hj)
      exact (hl p q hp hq).trans (ordinary_le_join hJ hh le_rfl _ _)
    all_goals contradiction
  · rintro (i | _) hi
    · obtain ⟨p, hp, rfl⟩ := (show ∃ p, latticeRadius (p - o) = d ∧ a p = i from hi)
      rw [one_left]
      exact ha p hp
    · exact False.elim hi
  · rintro (i | _) hi
    · obtain ⟨p, hp, rfl⟩ := (show ∃ p, latticeRadius (p - o) = d ∧ a p = i from hi)
      rw [one_left, mul_comm u]
      exact (one_upper hJ h x (a p)).trans (add_le_add (hb p hp)
        (mul_le_mul_of_nonneg_left (ha p hp) hm))
    · exact False.elim hi

end UniqueCFT.Contact
end
