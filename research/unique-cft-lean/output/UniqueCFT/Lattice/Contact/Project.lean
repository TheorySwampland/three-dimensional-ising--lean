module

public import UniqueCFT.Lattice.Contact.ReflectPair
public import UniqueCFT.Lattice.Contact.Ordinary

/-! Uniform prediction of one spin and a centered difference under a
prescribed lattice boundary. Realize the pattern by signed fields and
pass the finite-strength comparisons to the pinning limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open UniqueCFT.Mixing IsingI.Harnack IsingI.BoxHit
open Filter Topology

/-- Uniform cost of predicting one central spin from its boundary. -/
def CenterBound (ν : CriticalState) (C : ℝ) : Prop :=
  ∀ {D : Finset Site} {o : Site} {t : ℕ}, Grid.translate o (box t) ⊆ D → 0 < t →
    ∀ σ, |project (coupling (Grid.graph D)) (surface D o t) (spinAt D o) σ| ≤
      C * Real.sqrt (density ν t)

/-- Uniform cost of a centered spin difference at either lattice step. -/
def CenterStepBound (ν : CriticalState) (C : ℝ) : Prop :=
  ∀ {D : Finset Site} {o : Site} {t : ℕ}, Grid.translate o (box t) ⊆ D → 4 ≤ t →
    ∀ {e : Site}, latticeRadius e ≤ 2 → ∀ σ,
      |project (coupling (Grid.graph D)) (surface D o t)
        (fun η => spinAt D (o + e) η - spinAt D (o - e) η) σ| ≤
      C * Real.sqrt (density ν t) / (t : ℝ)

theorem project_bound_of_field {D : Finset Site} {o : Site} {t : ℕ}
    (F : (↥D → Bool) → ℝ) (σ : ↥D → Bool) {M : ℝ}
    (h : ∀ h, Wiring.Beyond o t h → |average (coupling (Grid.graph D)) h F| ≤ M) :
    |project (coupling (Grid.graph D)) (surface D o t) F σ| ≤ M := by
  let w := fun i : ↥(surface D o t) => σ i.val
  apply le_of_tendsto (tendsto_pattern_average (coupling (Grid.graph D)) _ w F).abs
  refine Eventually.of_forall fun v => h _ ?_
  intro i hi
  exact dite_eq_right (fun hmem => hi.ne (mem_surface.mp hmem))

theorem exists_project_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ CenterBound ν C ∧ CenterStepBound ν C := by
  obtain ⟨A, hA, hm⟩ := exists_center_mean.{0} ν
  obtain ⟨B, hB, hl⟩ := exists_grid_lipschitz ν
  let C := max A (4 * B)
  have hCA : A ≤ C := le_max_left _ _
  have hCB : 4 * B ≤ C := le_max_right _ _
  refine ⟨C, hA.trans_le hCA, ?_, ?_⟩
  · intro D o t hT ht σ
    let z : ↥D := ⟨o, hT (IsingI.WireBound.center_mem o t)⟩
    apply project_bound_of_field
    intro h hh
    have he : spinAt D o = fun η => sgn (η (gridSite z o)) := by
      funext η
      rw [spinAt_mem z.property, gridSite, dite_eq_left z.property]
    rw [he]
    refine (hm (coupling_nonneg _) ht (intact_grid z hT) (h := h) ?_).trans
      (mul_le_mul_of_nonneg_right hCA (Real.sqrt_nonneg _))
    intro i hi
    exact hh _ (by rwa [gridSite_val z hT i hi.le])
  · intro D o t hT ht e he σ
    have h₁ : latticeRadius (o + e - o) ≤ 2 := by rwa [offset_radius]
    have h₂ : latticeRadius (o - e - o) ≤ 2 := by
      rw [show o - e - o = -(o + e - o) by abel]
      simpa [latticeRadius] using h₁
    let x : ↥D := ⟨o + e, hT (mem_cube.mpr (by omega))⟩
    let y : ↥D := ⟨o - e, hT (mem_cube.mpr (by omega))⟩
    have hp : SameParity x.val y.val := by
      intro i
      simp only [x, y, Pi.add_apply, Pi.sub_apply]
      omega
    have hd : latticeRadius (x.val - y.val) ≤ 4 := by
      have hu := radius_triangle (o + e) o (o - e)
      rw [radius_symm o (o - e)] at hu
      change latticeRadius (o + e - (o - e)) ≤ 4
      omega
    apply project_bound_of_field
    intro h hh
    rw [average_sub, funext (spinAt_mem x.property), funext (spinAt_mem y.property)]
    refine (hl D o t (by omega) hT h hh x y (h₁.trans (by omega))
      (h₂.trans (by omega)) hp).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hd :
      (latticeRadius (x.val - y.val) : ℝ) ≤ 4) hB.le).trans ((mul_comm _ _).trans_le hCB)

end UniqueCFT.Contact
end
