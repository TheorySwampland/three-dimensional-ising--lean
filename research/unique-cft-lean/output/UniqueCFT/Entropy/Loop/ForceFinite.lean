module

public import UniqueCFT.Entropy.Loop.ForcePressure
public import UniqueCFT.Entropy.Mutual.ExteriorDecay
public import UniqueCFT.Entropy.Repair.Score
import Mathlib.Tactic.Linarith

/-! On a bounded region the two-sided pressure is the ordinary
conditional increment. The proof uses only exterior decoupling for
two fixed regions differing by the single root site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {A : Set Site} {K : Finset Site}

/-- K is precisely the part of A visible after deleting the root. -/
def Represents (A : Set Site) (K : Finset Site) : Prop :=
  ∀ i, i ∈ K ↔ i ≠ 0 ∧ i ∈ A

theorem Represents.finite (h : Represents A K) (hs : Submodular S) (hb : SiteBound S M) :
    lower S A = increment S 0 K := by
  refine tendsto_nhds_unique (tendsto_lower hs hb A) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop K] with W hW
  have he : observed A W = K := by
    ext i
    rw [mem_observed, h i]
    exact ⟨fun hi => ⟨hi.1.1,hi.2⟩, fun hi => ⟨⟨hi.1,hW ((h i).mpr hi)⟩,hi.2⟩⟩
  rw [he]

theorem Represents.outside (h : Represents A K) (W : Finset Site) :
    observed Aᶜ W = W \ insert 0 K := by
  ext i
  simp only [mem_observed, Finset.mem_sdiff, Finset.mem_insert, h i, Set.mem_compl_iff]
  tauto

theorem Represents.insert_outside (h : Represents A K) {W : Finset Site} (hW : 0 ∈ W) :
    insert 0 (observed Aᶜ W) = W \ K := by
  ext i
  simp only [Finset.mem_insert, mem_observed, Finset.mem_sdiff, h i, Set.mem_compl_iff]
  by_cases hi : i = 0
  · subst i
    simp [hW]
  · tauto

theorem Represents.exterior (h : Represents A K) (hs : Submodular S) (hb : SiteBound S M)
    (he : ExteriorDecay S) : lower S Aᶜ = -increment S 0 K := by
  have ht := ((he (insert 0 K)).sub (he K)).sub
    (tendsto_const_nhds (x := increment S 0 K))
  rw [sub_zero, zero_sub] at ht
  refine tendsto_nhds_unique (tendsto_lower hs hb Aᶜ) (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop ({0} : Finset Site)] with W hW
  have h₀ : 0 ∈ W := hW (Finset.mem_singleton_self 0)
  dsimp only [increment]
  rw [h.insert_outside h₀, h.outside]
  ring

theorem Represents.score_eq (h : Represents A K) (hs : Submodular S) (hb : SiteBound S M)
    (he : ExteriorDecay S) : score S A = increment S 0 K := by
  rw [score, h.finite hs hb, h.exterior hs hb he]
  ring

theorem finite_score (hs : Submodular S) (hb : SiteBound S M) (he : ExteriorDecay S)
    {B : Set ℂ} (hB : Window B) (a : Circle) (z : ℂ) :
    score S (condition B z a) = Repair.score S B a z :=
  Represents.score_eq (A := condition B z a) (K := Repair.environment B a z)
    (fun i => Repair.mem_env hB a z i) hs hb he

theorem finite_pressure (hs : Submodular S) (hb : SiteBound S M) (he : ExteriorDecay S)
    {B : Set ℂ} (hB : Window B) (z : ℂ) :
    pressure S B z = Repair.pressure S B z :=
  integral_congr_ae (Eventually.of_forall fun a => finite_score hs hb he hB a z)

end UniqueCFT.Entropy.Sweep.TwoSided
end
