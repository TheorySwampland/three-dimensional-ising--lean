module

public import UniqueCFT.Lattice.Erasure.Transfer
public import UniqueCFT.Lattice.Contact.LayerContact
public import UniqueCFT.Lattice.Contact.Volume

/-!
# An intact field-free buffer

The protected window contains one extra layer around the volume estimate.
Consequently the closed exits of a protected record induce no vertical
coupling at any site used for the two-layer comparison.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Grid
open UniqueCFT.Contact UniqueCFT.Mixing
open IsingI.Harnack (coupling)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Vertex set representing a complete cube of radius r. -/
def window (a : Site → V) (o : Site) (r : ℕ) : Finset V :=
  (translate o (box r)).image a

/-- Even-sublattice receiving set for the cluster volume. -/
def receiver (a : Site → V) (o : Site) (D s : ℕ) : Finset V :=
  (evenCube o (3 * (D * s))).image a

omit [Fintype V] in
theorem mem_window {a : Site → V} {o : Site} {r : ℕ} {v : V} :
    v ∈ window a o r ↔ ∃ i, latticeRadius (i - o) ≤ r ∧ a i = v := by
  simp only [window, Finset.mem_image, IsingI.Harnack.mem_cube]

omit [Fintype V] in
theorem notMem_window {a : Site → V} {o : Site} {r : ℕ} {v : V} :
    v ∉ window a o r ↔ Outside a o r v := by
  simp only [mem_window, Outside, not_exists, not_and]

variable {ν : CriticalState} {a : Site → V} {o : Site} {K D s r : ℕ} {C : ℝ}
variable (g : RandomCurrent.Graph V E) (h : V → ℝ) (x : V) (J : Finset V)

omit [Fintype V] [DecidableEq E] in
theorem exitStrength_zero (H : Intact (coupling g) a o r)
    {R : Finset V} (hd : Disjoint R (window a o r))
    (i : Site) (hi : latticeRadius (i - o) < r) : exitStrength g R (a i) = 0 := by
  refine Finset.sum_eq_zero fun v hv => ?_
  have hx := notMem_window.mp (Finset.disjoint_left.mp hd hv)
  obtain ⟨hl, hr⟩ := H.disconnected i hi v hx
  rw [hl, hr, add_zero]

theorem protected_record_bound (m : MeanBound.{0} ν K D C)
    (hD : 1 ≤ D) (hK : 4 * D ≤ K) (hs : 0 < s) (hr : K * s < r)
    (H : Intact (coupling g) a o r) (hx : Outside a o r x)
    (hh : ∀ i, latticeRadius (i - o) ≤ r → h (a i) = 0)
    (hj : J.Nonempty) (hJ : J ⊆ window a o s) :
    RecordBound g h x J (receiver a o D s) (window a o r) (2 * C / volumeScale ν s) := by
  intro R hd hxR
  have hbox (i : Site) (hi : latticeRadius (i - o) ≤ K * s) :
      a i ∈ Finset.univ \ R :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hd
      (mem_window.mpr ⟨i, hi.trans hr.le, rfl⟩)⟩
  have hk : 0 ≤ |h| + exitStrength g R := add_nonneg (abs_nonneg _) (exitStrength_nonneg g R)
  have hz (i : Site) (hi : latticeRadius (i - o) ≤ K * s) :
      (|h| + exitStrength g R) (a i) = 0 := by
    simp only [Pi.add_apply, Pi.abs_apply, hh i (hi.trans hr.le), abs_zero,
      exitStrength_zero g H hd i (hi.trans_lt hr), add_zero]
  exact m.residual_sum g _ _ hD hK hs (H.shrink hr.le) (hx.shrink hr.le)
    hbox hk hz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxR⟩) hj
    (fun _ hv => mem_window.mp (hJ hv))

/-- Quantitative hypothesis for the only arm estimate used in the erasure
argument. Its endpoints are the protected cube and an arbitrary exterior set. -/
def BufferBound (b : ℕ) : Prop :=
  ∀ {U : Type} [Fintype U] (L : U → U → ℝ), (∀ u v, 0 ≤ L u v) →
    ∀ (e : Site → U) (p : Site) (n : ℕ), 0 < n → Intact L e p (b * n) →
    ∀ X Y : Finset U, (∀ u ∈ X, ∃ i, latticeRadius (i - p) ≤ n ∧ e i = u) →
      (∀ y ∈ Y, Outside e p (b * n) y) → Wiring.wiredCorrelation L X Y ≤ 1 / 4

theorem window_arm_bound {b : ℕ} (hb : BufferBound b) (hr : 0 < r)
    (H : Intact (coupling g) a o (b * r))
    (hh : ∀ i, latticeRadius (i - o) ≤ b * r → h (a i) = 0) :
    ArmBound g h (window a o r) := by
  intro A hA
  rw [Wiring.fkWiredConnection_eq, Wiring.couplingOn_univ, Wiring.wiredCorrelation_comm]
  refine hb _ (IsingI.Harnack.coupling_nonneg g) a o r hr H _ A
    (fun _ hv => mem_window.mp hv) ?_
  intro v hv i hi he
  exact hA v hv (he ▸ hh i hi)

theorem buffered_hit_le_volume (m : MeanBound.{0} ν K D C) (hC : 0 < C)
    (hD : 1 ≤ D) (hK : 4 * D ≤ K) (hs : 0 < s) (hr : K * s < r)
    {b : ℕ} (hb : 2 ≤ b) (hbuf : BufferBound b)
    (H : Intact (coupling g) a o (b * r)) (hx : Outside a o (b * r) x)
    (hh : ∀ i, latticeRadius (i - o) ≤ b * r → h (a i) = 0)
    (hj : J.Nonempty) (hJ : J ⊆ window a o s) :
    opposite (coupling g) h x (hit g x J) ≤
      4 * C * opposite (coupling g) h x (volume g x (receiver a o D s) (volumeScale ν s)) := by
  have hr' : r ≤ b * r := Nat.le_mul_of_pos_left _ (by omega)
  have hv : 0 < volumeScale ν s := by
    have := IsingI.BoxHit.density_pos ν hs
    unfold volumeScale
    positivity
  exact hit_le_volume g h x J _ _ hC.le hv
    (protected_record_bound g h x J m hD hK hs hr (H.shrink hr') (hx.shrink hr')
      (fun i hi => hh i (hi.trans hr')) hj hJ)
    (window_arm_bound g h hbuf (by omega) H hh)

end UniqueCFT.Erasure

end
