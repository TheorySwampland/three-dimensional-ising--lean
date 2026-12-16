module

public import UniqueCFT.Lattice.Erasure.Contact
public import UniqueCFT.Lattice.Observation.FourthWindow

/-! The same intact window and the same even receiver can be used
for the terminal hit estimate and the fourth moment of its volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Contact Overlap IsingI.Harnack

namespace Contact

variable {V : Type*} {L : V → V → ℝ} {a : Site → V} {o : Site} {R : ℕ}

/-- The center in absolute coordinates of the embedded ordinary cube. -/
def center (o : Site) (R : ℕ) : ↥(translate o (box R)) :=
  ⟨o, IsingI.WireBound.center_mem o R⟩

theorem Intact.windowEmbedding (H : Intact L a o R) (hL : ∀ i j, 0 ≤ L i j) :
    WindowEmbedding L H.embedding (center o R) R := by
  refine ⟨hL, H.embedding_edge, ?_⟩
  intro i hi x hx
  obtain ⟨h₁, h₂⟩ := H.disconnected i.val hi x (H.not_mem_embedding hx)
  exact (congrArg₂ (· + ·) h₂ h₁).trans (add_zero _)

end Contact

namespace Erasure

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {a : Site → V} {o : Site} {s D b b' : ℕ} {ν : CriticalState} {C K : ℝ}

/-- Lattice elements of the receiving set, before mapping into the ambient graph. -/
def innerReceiver (o : Site) (R D s : ℕ) : Finset ↥(translate o (box R)) :=
  Finset.univ.filter fun i => i.val ∈ evenCube o (3 * (D * s))

theorem innerReceiver_radius {R : ℕ} (i : ↥(translate o (box R)))
    (hi : i ∈ innerReceiver o R D s) :
    latticeRadius (i.val - (Contact.center o R).val) ≤ 3 * D * s := by
  rw [Nat.mul_assoc]
  exact mem_cube.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).1

omit [Fintype V] in
theorem receiver_eq_map {L : V → V → ℝ} (H : Intact L a o (b * s)) (hb : 4 * D ≤ b) :
    receiver a o D s = (innerReceiver o (b * s) D s).map H.embedding := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hr := mem_cube.mp (Finset.mem_filter.mp hi).1
    have hd := Nat.mul_le_mul_right s hb
    rw [Nat.mul_assoc] at hd
    let j : ↥(translate o (box (b * s))) := ⟨i, mem_cube.mpr (by omega)⟩
    exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  · intro hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_image.mpr ⟨i.val, (Finset.mem_filter.mp hi).2, rfl⟩

theorem HitBound.enlarge (h : HitBound ν b D C) (hb : b ≤ b') : HitBound ν b' D C := by
  intro V E _ _ _ _ g a o s hs H x h₀ J hx hh hJ
  have ht := Nat.mul_le_mul_right s hb
  exact h g a o s hs (H.shrink ht) x h₀ J (hx.shrink ht)
    (fun i hi => hh i (hi.trans ht)) hJ

theorem WindowFourth.enlarge (h : WindowFourth ν D b K) (hb : b ≤ b') :
    WindowFourth ν D b' K := by
  intro V E _ _ _ _ g T z s e hs H I x h₀ hI hx hh
  have ht := Nat.mul_le_mul_right s hb
  have H' : WindowEmbedding (coupling g) e z (b * s) :=
    ⟨H.nonneg, H.induced, fun i hi => H.cut i (hi.trans_le ht)⟩
  exact h g hs H' I x h₀ hI (fun i hi => hx i (hi.trans_le ht))
    (fun i hi => hh i (hi.trans_le ht))

/-- Uniform fourth moment in the exact convention of the hit estimate. -/
def ReceiverFourth (ν : CriticalState) (b D : ℕ) (K : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : RandomCurrent.Graph V E) (a : Site → V) (o : Site) (s : ℕ), 0 < s →
    Intact (coupling g) a o (b * s) →
    ∀ (x : V) (h : V → ℝ), Outside a o (b * s) x →
      (∀ i, latticeRadius (i - o) ≤ b * s → h (a i) = 0) →
      opposite (coupling g) h x
        (fun σ τ => volume g x (receiver a o D s) (volumeScale ν s) σ τ ^ 4) ≤ K

theorem WindowFourth.receiver_fourth (h : WindowFourth ν (3 * D) b K) (hb : 4 * D ≤ b) :
    ReceiverFourth ν b D K := by
  intro V E _ _ _ _ g a o s hs H x h₀ hx hh
  rw [receiver_eq_map H hb]
  exact h g hs (H.windowEmbedding (coupling_nonneg _)) _ x h₀ innerReceiver_radius
    (fun i hi => hx i.val hi.le) (fun i hi => hh i.val hi.le)

/-- The two original comparisons can be taken at the same buffer radius. -/
theorem exists_hit_window (ν : CriticalState) :
    ∃ (b D : ℕ) (C K : ℝ), 1 ≤ D ∧ 4 * D ≤ b ∧ 1 ≤ C ∧ 1 ≤ K ∧
      HitBound ν b D C ∧ WindowFourth ν (3 * D) b K := by
  obtain ⟨b, D, C, hD, hb, hC, hm⟩ := exists_hit_bound ν
  obtain ⟨b', K, _, hK, h4⟩ := exists_window_volume_fourth ν (3 * D) (by omega)
  exact ⟨max b b', D, C, K, hD, hb.trans (le_max_left _ _), hC, hK,
    hm.enlarge (le_max_left _ _), h4.enlarge (le_max_right _ _)⟩

/-- A single set of constants for both inequalities on the same receiver. -/
theorem exists_hit_fourth (ν : CriticalState) :
    ∃ (b D : ℕ) (C K : ℝ), 1 ≤ D ∧ 4 * D ≤ b ∧ 1 ≤ C ∧ 1 ≤ K ∧
      HitBound ν b D C ∧ ReceiverFourth ν b D K := by
  obtain ⟨b, D, C, K, hD, hb, hC, hK, hm, h4⟩ := exists_hit_window ν
  exact ⟨b, D, C, K, hD, hb, hC, hK, hm, h4.receiver_fourth hb⟩

end Erasure
end UniqueCFT
end
