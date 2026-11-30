module

public import NonzeroQFT.SelectionMirrorComparison

/-! Diagonal site mirrors bring each coordinate above a fixed fraction of the axial radius. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

private theorem SiteMirrorComparison.raise_coordinate {ν : CriticalState}
    (m : SiteMirrorComparison ν) (x : Site) {j : Fin 3} (hj : j ≠ 0) {b : ℤ}
    (hb : 0 ≤ b) (h0 : 2 * b ≤ x 0) (hxj : 0 ≤ x j) :
    ∃ y : Site, spinCorrelation ν x ≤ spinCorrelation ν y ∧
      x 0 - b ≤ y 0 ∧ b ≤ y j ∧ ∀ i, i ≠ 0 → i ≠ j → y i = x i := by
  by_cases h : b ≤ x j
  · exact ⟨x, le_rfl, by omega, h, fun _ _ _ => rfl⟩
  · let k := x 0 - x j - b
    have hk : 0 ≤ k := by dsimp [k]; omega
    have hle : k ≤ x 0 - x j := by dsimp [k]; omega
    let y := Function.update (Function.update x 0 (x j + k)) j (x 0 - k)
    refine ⟨y, m.diagonal x 0 j (Ne.symm hj) k hk hle, ?_, ?_, ?_⟩
    · simp only [y, Function.update_of_ne (Ne.symm hj), Function.update_self, k]
      omega
    · simp only [y, Function.update_self, k]
      omega
    · intro i hi hij
      simp only [y, Function.update_of_ne hij, Function.update_of_ne hi]

/-- From a nonnegative site with first coordinate `r`, two diagonal reflections
suffice to raise every coordinate to at least `⌊r/8⌋` without decreasing the correlation. -/
theorem SiteMirrorComparison.exists_balanced {ν : CriticalState} (m : SiteMirrorComparison ν)
    {r : ℕ} (x : Site) (h0 : x 0 = (r : ℤ)) (hn : ∀ i, 0 ≤ x i) :
    ∃ u : Site, spinCorrelation ν x ≤ spinCorrelation ν u ∧
      ∀ i, ((r / 8 : ℕ) : ℤ) ≤ u i := by
  let b : ℤ := (r / 8 : ℕ)
  have hb : 0 ≤ b := by exact Int.natCast_nonneg _
  have hr : 8 * b ≤ x 0 := by dsimp [b]; omega
  obtain ⟨y, hxy, hy0, hy1, hy⟩ := m.raise_coordinate x (j := 1) (by decide)
    hb (by omega) (hn 1)
  have hy2 : 0 ≤ y 2 := by
    rw [hy 2 (by decide) (by decide)]
    exact hn 2
  obtain ⟨u, hyu, hu0, hu2, hu⟩ := m.raise_coordinate y (j := 2) (by decide)
    hb (by omega) hy2
  refine ⟨u, hxy.trans hyu, ?_⟩
  change ∀ i : Fin 3, b ≤ u i
  intro i
  fin_cases i
  · change b ≤ u 0
    omega
  · change b ≤ u 1
    rwa [hu 1 (by decide) (by decide)]
  · exact hu2

end ConstructiveQFT.Model.Ising3D.ScalingLimit
