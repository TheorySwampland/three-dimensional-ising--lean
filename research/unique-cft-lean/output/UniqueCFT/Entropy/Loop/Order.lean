module

public import UniqueCFT.Entropy.Loop.Pressure

/-! Ordering the sites exposed during a rotating sweep. The strict
clock is exactly the observed past. Enlarging it to include all ties
still excludes the root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set

def index (d r : ℝ) (ω : Circle × ℂ) (i : Site) : ℝ := clock d r (position ω i)

def prior (d r : ℝ) (ties : Bool) (ω : Circle × ℂ) (i : Site) : Finset Site :=
  (observed d r ties ω.1 (position ω i)).image (fun j => j + i)

theorem mem_prior (d r : ℝ) (ties : Bool) (ω : Circle × ℂ) (i j : Site) :
    j ∈ prior d r ties ω i ↔ j ≠ i ∧ position ω j ∈ past d r (index d r ω i) ties := by
  have ht : j ∈ prior d r ties ω i ↔ j - i ∈ observed d r ties ω.1 (position ω i) := by
    rw [prior, Finset.mem_image]
    constructor
    · rintro ⟨_, h, rfl⟩
      simpa using h
    exact fun h => ⟨_, h, sub_add_cancel j i⟩
  rw [ht, mem_observed, sub_ne_zero, add_comm, ← position_add, sub_add_cancel, index]

theorem scoreSum_eq {S : Finset Site → ℝ} (hs : TranslationInvariant S)
    (d r : ℝ) (ties : Bool) (A : Set ℂ) (ω : Circle × ℂ) :
    scoreSum (score S d r ties) A ω =
      ∑ i ∈ sites ω A, increment S i (prior d r ties ω i) := by
  apply Finset.sum_congr rfl
  intro i _
  simpa only [score, prior, zero_add] using
    (hs.increment_add i 0 (observed d r ties ω.1 (position ω i))).symm

variable {a b d r : ℝ} {ω : Circle × ℂ} {i : Site}

theorem Gap.past_iff (h : Gap d r) (ha : a ∈ Icc 0 (π/2)) {z : ℂ} :
    z ∈ past d r a false ↔ z ∈ region d r 0 a := h.prefix ha |>.symm

theorem Gap.index_mem (h : Gap d r) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2))
    (hi : i ∈ sites ω (layer d r a b)) : index d r ω i ∈ Ico a b :=
  ((h.layer_iff ha hb).mp ((mem_sites (layer_window _ _ _ _).bounded).mp hi)).2

theorem Gap.before (h : Gap d r) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2))
    (hi : i ∈ sites ω (layer d r a b)) :
    prior d r false ω i ⊆
      sites ω (region d r 0 a) ∪ earlier (index d r ω) (sites ω (layer d r a b)) i := by
  intro j hj
  obtain ⟨_, hj⟩ := (mem_prior _ _ _ _ _ _).mp hj
  have ht := h.index_mem ha hb hi
  have hu : index d r ω i ∈ Icc 0 (π / 2) :=
    ⟨ha.1.trans ht.1, ht.2.le.trans hb.2⟩
  have hp := (h.past_iff hu).mp hj
  rw [Finset.mem_union, mem_sites (window _ _ _ _).bounded]
  by_cases hs : position ω j ∈ region d r 0 a
  · exact Or.inl hs
  refine Or.inr (Finset.mem_filter.mpr ⟨?_, hj.2.2⟩)
  rw [mem_sites (layer_window _ _ _ _).bounded]
  exact ⟨mono le_rfl ht.2.le hp, hs⟩

theorem Gap.after (h : Gap d r) (ha : a ∈ Icc 0 (π/2)) (hb : b ∈ Icc 0 (π/2))
    (hi : i ∈ sites ω (layer d r a b)) :
    sites ω (region d r 0 a) ∪ earlierOrTied (index d r ω) (sites ω (layer d r a b)) i ⊆
      prior d r true ω i := by
  intro j hj
  have ht := h.index_mem ha hb hi
  rw [mem_prior]
  rcases Finset.mem_union.mp hj with hs | he
  · rw [mem_sites (window _ _ _ _).bounded] at hs
    have hu := (h.prefix ha).mp hs
    have hv : index d r ω j < index d r ω i := hu.2.2.trans_le ht.1
    exact ⟨ne_of_apply_ne (index d r ω) hv.ne, hu.1, hu.2.1, hv.le⟩
  · obtain ⟨hj, hle⟩ := Finset.mem_filter.mp he
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    rw [mem_sites (layer_window _ _ _ _).bounded] at hj
    have hu := (h.prefix hb).mp hj.1
    exact ⟨hne, hu.1, hu.2.1, hle⟩

end UniqueCFT.Entropy.Sweep.ArcLoop
end
