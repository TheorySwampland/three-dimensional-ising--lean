module

public import IsingI.WireBound.Influence
import IsingI.Barrier.GKS

/-!
# Two finite-strength terminals

Each terminal carries a free sign, coupled to the ordinary spins by its own
field profile. The normalized difference of the two partition sums is the
correlation of these signs in a zero-field graph.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open IsingI WireBound

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Correlation of the two sign variables. -/
def wirePair (J : V → V → ℝ) (h k : V → ℝ) : ℝ :=
  (part J (h + k) - part J (h - k)) / (part J (h + k) + part J (h - k))

theorem wirePair_eq_join (J : V → V → ℝ) (h k : V → ℝ) :
    wirePair J h k = correlation (join J h k) 0 (.inr false) (.inr true) :=
  (pair_join J h k).symm

theorem wirePair_comm (J : V → V → ℝ) (h k : V → ℝ) :
    wirePair J h k = wirePair J k h := by
  rw [wirePair, wirePair, add_comm h k, ← neg_sub k h, part_neg]

variable {J : V → V → ℝ} {h k : V → ℝ}

theorem wirePair_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    0 ≤ wirePair J h k :=
  (wirePair_eq_join J h k).symm ▸ (pair_range hJ hh hk).1

/-- Finite fields always give a strictly positive weight to opposite signs. -/
theorem wirePair_lt_one (J : V → V → ℝ) (h k : V → ℝ) :
    wirePair J h k < 1 := by
  rw [wirePair, div_lt_one (add_pos (part_pos _ _) (part_pos _ _))]
  exact (sub_lt_self _ (part_pos _ _)).trans (lt_add_of_pos_right _ (part_pos _ _))

theorem wirePair_mono {f g : V → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hf : h ≤ f) (hg : k ≤ g) :
    wirePair J h k ≤ wirePair J f g := by
  rw [wirePair_eq_join, wirePair_eq_join]
  refine Barrier.correlation_mono_coupling (join_nonneg hJ hh hk) ?_ _ _
  rintro (i | a) (j | (_ | _))
  · exact le_rfl
  · exact hf i
  · exact hg i
  all_goals exact le_rfl

/-- Transport the free sign vertices along with an embedding of the original
graph. All ordinary and terminal couplings can increase along this operation. -/
theorem wirePair_le_of_embedding (e : V ↪ W) {L : W → W → ℝ} {f g : W → ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (hL : ∀ i j, 0 ≤ L i j)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hJL : ∀ i j, J i j ≤ L (e i) (e j))
    (hhf : ∀ i, h i ≤ f (e i)) (hkg : ∀ i, k i ≤ g (e i)) :
    wirePair J h k ≤ wirePair L f g := by
  rw [wirePair_eq_join, wirePair_eq_join]
  let E := e.sumMap (Function.Embedding.refl Bool)
  refine Barrier.correlation_le_of_embedding E (join_nonneg hJ hh hk)
    (join_nonneg hL hf hg) ?_ (.inr false) (.inr true)
  rintro (i | a) (j | (_ | _))
  · exact hJL i j
  · exact hhf i
  · exact hkg i
  all_goals exact le_rfl

end UniqueCFT.Wiring
end
