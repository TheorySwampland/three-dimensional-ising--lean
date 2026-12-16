module

public import UniqueCFT.Lattice.Erasure.Buffer
public import UniqueCFT.Lattice.Contact.Wired

/-!
# Hit-to-volume estimate with an arbitrary common exterior field

All scales refer to a finite ordinary lattice window in a larger
ferromagnetic network. The terminal need not lie on a lattice layer.
The hit test uses the original window and the volume test uses the
even sublattice in a fixed enlargement of it.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Contact UniqueCFT.Observation
open IsingI.Harnack (coupling)

/-- A uniform comparison in all finite ambient graphs at positive
integer scale. The graph, pins and common exterior field can vary. -/
def HitBound (ν : CriticalState) (b D : ℕ) (C : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : RandomCurrent.Graph V E) (a : Site → V) (o : Site) (s : ℕ), 0 < s →
    Intact (coupling g) a o (b * s) →
    ∀ (x : V) (h : V → ℝ) (J : Finset V), Outside a o (b * s) x →
      (∀ i, latticeRadius (i - o) ≤ b * s → h (a i) = 0) →
      J ⊆ window a o s →
      opposite (coupling g) h x (hit g x J) ≤
        C * opposite (coupling g) h x (volume g x (receiver a o D s) (volumeScale ν s))

/-- Contact estimate (6). Only a common field-free window and an
exterior terminal are required. No source condition is imposed on
the remainder after a boundary record is revealed. -/
theorem exists_hit_bound (ν : CriticalState) :
    ∃ (b D : ℕ) (C : ℝ), 1 ≤ D ∧ 4 * D ≤ b ∧ 1 ≤ C ∧ HitBound ν b D C := by
  obtain ⟨K, D, C, hD, hK, hC, m⟩ := exists_mean_bound.{0} ν
  obtain ⟨b, hb, hbuf⟩ := exists_wired_buffer.{0} ν
  have hkb : K + 1 ≤ b * (K + 1) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨b * (K + 1), D, max 1 (4 * C), hD, by omega, le_max_left _ _, ?_⟩
  intro V E _ _ _ _ g a o s hs H x h J hx hh hJ
  rw [Nat.mul_assoc] at H hx hh
  have hv : 0 < volumeScale ν s := by
    have := IsingI.BoxHit.density_pos ν hs
    unfold volumeScale
    positivity
  have hm : 0 ≤ opposite (coupling g) h x
      (volume g x (receiver a o D s) (volumeScale ν s)) :=
    Mixture.pairMean_nonneg _ _ _ (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_nonneg _ _ _ _)
      (volume_nonneg _ _ _ hv.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
  rcases J.eq_empty_or_nonempty with hj | hj
  · subst J
    have hz (σ τ : V → Bool) : hit g x ∅ σ τ = 0 := by
      simp [hit, clusterTest, bondTest, reaches, Mixing.fkConnects]
    refine le_trans ?_ (mul_nonneg (by positivity : 0 ≤ 4 * C) hm)
    simp [opposite, Mixture.pairMean, hz]
  · exact buffered_hit_le_volume g h x J m hC hD hK hs
      (by rw [Nat.add_mul]; omega) hb hbuf H hx hh hj hJ

end UniqueCFT.Erasure

end
