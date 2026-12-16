module

public import UniqueCFT.Lattice.Contact.Ghost
public import UniqueCFT.Lattice.Contact.Leg
public import UniqueCFT.Lattice.Contact.Field

/-! Uniform separation of wired terminals in an arbitrary exterior
network. Introduce a free sign for the outer source, use the one-leg
estimate on the enlarged graph and the one-arm bound on the original
graph, and then take both pinning strengths to infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open UniqueCFT.Mixing UniqueCFT.Wiring
open IsingI BoxHit

universe u

/-- Finite nonnegative sources at arbitrary strengths. The buffer can
be chosen to attain any fixed positive error. -/
theorem exists_wire_separation (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ {V : Type u} [Fintype V] (J : V → V → ℝ), (∀ i j, 0 ≤ J i j) →
      ∀ (a : Site → V) (o : Site) (r : ℕ), 0 < r → Intact J a o (b * r) →
      ∀ h k : V → ℝ, 0 ≤ h → 0 ≤ k → Supported a o r h →
      (∀ i, latticeRadius (i - o) < b * r → k (a i) = 0) → wirePair J h k ≤ ε := by
  obtain ⟨K, C, hK, hC, hleg⟩ := exists_leg_bound.{u} ν
  obtain ⟨A, hA, harm⟩ := exists_center_mean.{u} ν
  obtain ⟨m, hm, hd⟩ := exists_dilation ν 1 le_rfl (mul_pos hC hA) hε
  refine ⟨K + m, by omega, ?_⟩
  intro V _ J hJ a o r hr H h k hh hk hs hout
  have hs' : K * r ≤ (K + m) * r := by rw [Nat.add_mul]; omega
  have hf : 0 ≤ Ghost.field h 0 := by
    rintro (_ | i)
    · exact le_rfl
    · exact hh i
  have hx : Outside (fun i => some (a i)) o (K * r) none := fun _ _ => by simp
  have hv := Real.sqrt_pos.mpr (density_pos ν hr)
  have hmr : 0 < m * r := Nat.mul_pos hm hr
  rw [← ghost_mean]
  refine (hleg _ (Ghost.join_nonneg hJ hk) _ _ r _ hr
    ((H.ghost hout).shrink hs') hx _ hf hs.ghost (A * Real.sqrt (density ν (m * r)))
    (by positivity) ?_).trans ?_
  · intro i hi
    rw [ghost_correlation]
    have hroom : latticeRadius (i - o) + m * r ≤ (K + m) * r := by
      rw [Nat.add_mul]
      omega
    refine (le_abs_self _).trans (harm hJ hmr (H.subcube hroom) ?_)
    intro y hy
    apply hout
    have ht := Harnack.radius_triangle y i o
    omega
  · rw [div_mul_eq_mul_div, div_le_iff₀ hv, ← mul_assoc]
    exact hd r hr

/-- Wiring the two blocks gives the same separation estimate. -/
theorem exists_wired_separation (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ {V : Type u} [Fintype V] (J : V → V → ℝ), (∀ i j, 0 ≤ J i j) →
      ∀ (a : Site → V) (o : Site) (r : ℕ), 0 < r → Intact J a o (b * r) →
      ∀ U W : Finset V, (∀ v ∈ U, ∃ i, latticeRadius (i - o) ≤ r ∧ a i = v) →
      (∀ v ∈ W, Outside a o (b * r) v) → wiredCorrelation J U W ≤ ε := by
  obtain ⟨b, hb, hw⟩ := exists_wire_separation.{u} ν hε
  refine ⟨b, hb, ?_⟩
  intro V _ J hJ a o r hr H U W hU hW
  apply wiredCorrelation_le
  intro t ht
  refine hw J hJ a o r hr H _ _ (pinField_nonneg U ht) (pinField_nonneg W ht) ?_ ?_
  · intro v hv
    apply ite_eq_right
    intro h
    obtain ⟨i, hi, he⟩ := hU _ h
    exact hv i hi he
  · intro i hi
    exact ite_eq_right fun h => hW _ h i hi.le rfl

/-- A fixed choice sufficient to make the exterior arm event small. -/
theorem exists_wired_buffer (ν : CriticalState) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ {V : Type u} [Fintype V] (J : V → V → ℝ), (∀ i j, 0 ≤ J i j) →
      ∀ (a : Site → V) (o : Site) (r : ℕ), 0 < r → Intact J a o (b * r) →
      ∀ U W : Finset V, (∀ v ∈ U, ∃ i, latticeRadius (i - o) ≤ r ∧ a i = v) →
      (∀ v ∈ W, Outside a o (b * r) v) → wiredCorrelation J U W ≤ 1 / 4 :=
  exists_wired_separation ν (by norm_num)

end UniqueCFT.Contact
end
