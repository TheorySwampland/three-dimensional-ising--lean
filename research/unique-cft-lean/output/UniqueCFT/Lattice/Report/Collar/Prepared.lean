module

public import UniqueCFT.Lattice.Report.Collar.Physical

/-! First fix the two endpoint radii and choose the odds constant.
Only then choose the two observation annuli to make the missing energy
small. The entire outside record may grow without an upper bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.Transfer

def Prepared (ν : CriticalState) (U V : ℕ) (W : Finset Site) (r b : ℕ) (C ε : ℝ) : Prop :=
  box b ⊆ W ∧
    loss ν.val (box U \ box r) (box r) (W \ box V) +
      loss ν.val ((W \ box V) \ (W \ box b)) (W \ box b) (box r) ≤ ε ∧
    ∃ H : Finset Site, Wall ν (box r) (W \ box b) (box U) (W \ box V) H C ∧
      ∀ i ∈ H, U ≤ latticeRadius (i-0) ∧ latticeRadius (i-0) ≤ V

variable {a : ℕ → ℝ} {U V J : ℕ → ℕ} {W : ℕ → Finset Site} {x y z : ℝ}

theorem exists_prepared_narrow (ν : CriticalState) (ha : IsVanishingMesh a)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (hu : Physical a U x) (hv : Physical a V y) (hj : Physical a J z)
    (hw : ∀ᶠ n in atTop, box (J n) ⊆ W n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (r b : ℕ → ℕ) (x' y' : ℝ), x/2 < x' ∧ x' < x ∧ y < y' ∧ y' < z ∧
        Physical a r x' ∧ Physical a b y' ∧
        ∀ᶠ n in atTop, Prepared ν (U n) (V n) (W n) (r n) (b n) C ε := by
  obtain ⟨k, hp⟩ := physical_shell ha hx hy hz hu hv hj hw
  obtain ⟨b, C, _, hc, ho⟩ := exists_wall ν k
  refine ⟨C, hc, ?_⟩
  intro ε he
  obtain ⟨b', N, _, hn, hl⟩ := exists_wall_loss ν k he
  obtain ⟨R, r, t, x', y', hx', hx'', hy', hz', hr, ht, hR, hs⟩ := hp N hn
  refine ⟨r, _, x', y', hx', hx'', hy', hz', hr, ht, ?_⟩
  filter_upwards [hs, hR.eventually (eventually_ge_atTop b),
    hR.eventually (eventually_ge_atTop b')] with n hs' hb hb'
  obtain ⟨h, hu', hsh⟩ := hs'
  rw [← hu']
  have hg := hsh.gap
  refine ⟨(box_sub (Nat.le_add_right _ _)).trans hsh.room, hl hb' hsh,
    _, ho hb hsh, ?_⟩
  intro i hi
  rw [mem_shell.mp hi]
  omega

theorem exists_prepared (ν : CriticalState) (ha : IsVanishingMesh a)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (hu : Physical a U x) (hv : Physical a V y) (hj : Physical a J z)
    (hw : ∀ᶠ n in atTop, box (J n) ⊆ W n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (r b : ℕ → ℕ) (x' y' : ℝ), 0 < x' ∧ x' < x ∧ y < y' ∧
        Physical a r x' ∧ Physical a b y' ∧
        ∀ᶠ n in atTop, Prepared ν (U n) (V n) (W n) (r n) (b n) C ε := by
  obtain ⟨C, hc, hp⟩ := exists_prepared_narrow ν ha hx hy hz hu hv hj hw
  refine ⟨C, hc, ?_⟩
  intro ε he
  obtain ⟨r, b, x', y', hx', hx'', hy', _, hr, ht, h⟩ := hp ε he
  exact ⟨r, b, x', y', (half_pos hx).trans hx', hx'', hy', hr, ht, h⟩

end UniqueCFT.Report.Collar
end
