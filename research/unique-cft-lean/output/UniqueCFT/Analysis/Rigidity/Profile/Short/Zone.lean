module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Band
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Source
import Mathlib.Tactic.Positivity

/-! The same band supplies all three comparison windows. The two
small radii may be chosen independently of the retained channels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Filter Set

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] {b d : ℕ}
    {S : Set (Config ι)} {i : ι} {r : ℝ} {δ : Gap κ}
    {v : Config (Option ι) → Point κ} {u : Nodes ι → Grid κ}

def Located (b d : ℕ) (S : Set (Config ι)) (i : ι) (r : ℝ)
    (δ : Gap κ) (u : Nodes ι → Grid κ) : Prop :=
  ∃ A : ℝ, ∀ᶠ j in zone b d S i r,
    size (site b (level d j.1) (u j.2.2)) ≤ A ∧
      scale b j/2 ≤ (b:ℝ)^level d j.1*δ.val (site b (level d j.1) (u j.2.2))

theorem locate (hc : Covered S i δ v) (hu : ∀ n z, site b n (u z) = v (site b n z))
    (hb : 2 ≤ b) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ r, r ≤ a → Located b d S i r δ u := by
  obtain ⟨a,A,ha,_,h⟩ := hc
  refine ⟨a,ha,fun r hr => ⟨A,?_⟩⟩
  filter_upwards [zone_active,zone_small hb hd ha] with j hj hz
  obtain ⟨hx,hy⟩ := h _ hj.1 _ (hj.2.1.trans hr) hz
  rw [hu]
  exact ⟨hx,hj.2.2.1.trans (mul_le_mul_of_nonneg_left hy (by positivity))⟩

theorem locate_all [Nontrivial ι] [DecidableEq ι]
    (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) (i : ι)
    (hb : 2 ≤ b) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ r, r ≤ a →
      Located b d S i r (separation (Option ι)) id ∧
      Located b d S i r (separation ι) dropGrid ∧
      Located b d S i r (radial (Fin 3)) (gapGrid i) := by
  obtain ⟨a,ha,h₁⟩ := locate (u := id) (full_covered i hS hδ) (fun _ _ => rfl) hb hd
  obtain ⟨c,hc,h₂⟩ := locate (u := dropGrid) (drop_covered i hS hδ)
    (site_dropGrid b) hb hd
  obtain ⟨e,he,h₃⟩ := locate (u := gapGrid i) (gap_covered S i)
    (fun n => site_gapGrid b n i) hb hd
  refine ⟨min a (min c e),lt_min ha (lt_min hc he),fun r hr => ?_⟩
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp hr
  exact ⟨h₁ r h₄, h₂ r (le_min_iff.mp h₅).1, h₃ r (le_min_iff.mp h₅).2⟩

variable [DecidableEq κ] [Nonempty κ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V]

theorem Located.compare (h : Located b d S i r δ u) (s : Source b δ V) :
    Power (zone b d S i r) (scale b)
      (fun j => s.entry (level d j.1) (u j.2.2)) ∧
    Rapid (zone b d S i r) (scale b)
      (fun j => s.value (site b (level d j.1) (u j.2.2)) -
        s.entry (level d j.1) (u j.2.2)) := by
  obtain ⟨_,hu⟩ := h
  exact s.compare (u := fun j : Index ι => u j.2.2) zone_level hu

end UniqueCFT.Rigidity.Profile.Short
end
