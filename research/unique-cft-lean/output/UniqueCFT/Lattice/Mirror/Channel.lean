module

public import UniqueCFT.Lattice.Mirror.Patch
public import UniqueCFT.Lattice.Mirror.Prediction
public import UniqueCFT.Lattice.Mirror.Cover.Observable

/-! Uniform shell estimates for the two spin-parity choices, expressed
in normalized Gibbs expectations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid RandomCurrent.Graph
open Filter IsingI.BoxHit Mixing

/-- The density ratio enters once for even-spin readings and through
its square root if the global spin parity is unrestricted. -/
def channelRatio (ν : CriticalState) (evenSpin : Bool) (r R : ℕ) : ℝ :=
  if evenSpin then density ν R / density ν r else Real.sqrt (density ν R / density ν r)

theorem channelRatio_nonneg (ν : CriticalState) (evenSpin : Bool) {r R : ℕ}
    (hr : 0 < r) (hR : 0 < R) : 0 ≤ channelRatio ν evenSpin r R := by
  unfold channelRatio
  split
  · exact div_nonneg (density_pos ν hR).le (density_pos ν hr).le
  · exact Real.sqrt_nonneg _

private theorem normalize_bound {N : ℕ} {i : Fin 3} {c : ℝ}
    {F : (↥(box N) → Bool) → ℝ}
    (h : |spinAvg (fun σ => weight (graph (box N)) Finset.univ σ * F σ)| ≤
      (foldedBox N i).vacuum * c) :
    |DSS.average (IsingI.Harnack.coupling (graph (box N))) 0 F| ≤ c := by
  rw [spinAvg_eq_average_univ, abs_mul, abs_of_pos ((graph (box N)).Z_pos _)] at h
  exact le_of_mul_le_mul_left h ((graph (box N)).Z_pos _)

/-- Unit-bounded shell tests on all sufficiently large boxes. Only the
threshold for the outer exhaustion depends on the two prescribed radii. -/
theorem exists_shell_bound (ν : CriticalState) (evenSpin : Bool) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ (r R : ℕ), 0 < r → b * r ≤ R → ∀ i : Fin 3, ∀ᶠ N : ℕ in atTop,
        ShellBound N i r R evenSpin (C * ((r : ℝ) / R) * channelRatio ν evenSpin r R) := by
  obtain ⟨_, _, _, hC, hb⟩ := exists_patch_bound ν
  cases evenSpin
  · obtain ⟨b, D, hb', hD, h⟩ := exists_odd_shell ν hC hb
    refine ⟨b, D, hb', hD, ?_⟩
    intro r R hr hR i
    filter_upwards [h r R hr hR i] with N hN
    intro F H hf hh lf lh ho _
    exact normalize_bound (i := i) (F := fun σ => F σ * H σ) (hN F H hf hh lf lh ho)
  · obtain ⟨b, D, hb', hD, h⟩ := exists_even_odd_shell ν hC hb
    refine ⟨b, D, hb', hD, ?_⟩
    intro r R hr hR i
    filter_upwards [h r R hr hR i] with N hN
    intro F H hf hh lf lh ho he
    exact normalize_bound (i := i) (F := fun σ => F σ * H σ) (hN F H hf hh lf lh ho (he rfl))

end UniqueCFT.Mirror
end
