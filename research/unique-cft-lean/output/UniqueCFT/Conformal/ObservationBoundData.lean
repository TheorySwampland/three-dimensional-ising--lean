module

public import UniqueCFT.Conformal.ObservationBound
public import UniqueCFT.Observation.LayerData

/-! Specializing finite observation tables to the exponents of the Ising
field. The table is allowed to depend on a microscopic tolerance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

namespace Observation

/-- The moments of a ball of radius r have size r^(3−Δ). The two-box
gain is 2Δ. All finite observation data use these same exponents. -/
structure Scale.Calibrated (s : Scale) (Δ δ : ℝ) (j : ℕ) : Prop where
  mix : s.q = 2 * Δ
  gain : s.η = observationGain Δ
  inner : s.β = 3 - Δ
  loss : s.δ = δ
  order : s.j = j

/-- Choose the parameters required for summing the ordinary and exceptional
cells. The two inequalities defining the gain follow from the same minimum. -/
def Window.scale {N M L h Δ δ : ℝ} (w : Window N M L h)
    (hlo : 1/2 < Δ) (hδ : 0 < δ) (j : ℕ) : Scale where
  N := N
  M := M
  L := L
  h := h
  q := 2 * Δ
  η := observationGain Δ
  β := 3 - Δ
  δ := δ
  j := j
  hM := w.hM
  hMN := w.hMN
  hL := w.hL
  hh := w.hh
  hq := by linarith
  hδ := hδ.le
  hη := (min_le_right _ _).trans (by linarith)
  hmix := by
    have : observationGain Δ ≤ 2 * Δ - 1 := min_le_left _ _
    linarith
  hinner := by
    have : observationGain Δ ≤ 1 - Δ := min_le_right _ _
    linarith

/-- A finite table certificate for each sufficiently large observation
window. The deformation and screening thresholds can vary with the test,
loss, and order. The constant B is independent of all three lengths and
of the microscopic tolerance. -/
def TableBound (Δ : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ j : ℕ, 0 < j →
    ∃ B R ε : ℝ, 1 ≤ B ∧ 0 < ε ∧
      ∀ s : Scale, s.Calibrated Δ δ j → Window s.N s.M s.L s.h →
        R ≤ s.N → R ≤ s.M → R ≤ s.L → s.h < ε → s.M / s.N < ε →
        s.N * s.L * s.h < ε → s.M ^ 2 * s.L * s.h / s.N < ε →
        ∀ τ : ℝ, 0 < τ → ∃ T : Table, s.ControlledTable B τ (G s.N s.h) T

/-- Extract the calibrated sequence needed by the asymptotic argument.
The estimates at different values of k need not use the same finite table. -/
theorem TableBound.eventually_table {Δ δ : ℝ} {G : ℝ → ℝ → ℝ}
    (ht : TableBound Δ G) (hlo : 1/2 < Δ) (hδ : 0 < δ) (hδ' : δ < 1/2)
    {j : ℕ} (hj : 0 < j) {N M L h : ℕ → ℝ} (r : ObservationRegime N M L h) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ k in atTop, ∃ w : Window (N k) (M k) (L k) (h k),
      ∀ τ : ℝ, 0 < τ → ∃ T : Table,
        (w.scale hlo hδ j).ControlledTable B τ (G (N k) (h k)) T := by
  obtain ⟨B, R, ε, hB, hε, hb⟩ := ht δ hδ hδ' j hj
  refine ⟨B, hB, ?_⟩
  filter_upwards [r.eventually_window, r.largeN.eventually (eventually_ge_atTop R),
    r.largeM.eventually (eventually_ge_atTop R), r.largeL.eventually (eventually_ge_atTop R),
    r.smallStep.eventually_lt_const hε, r.smallThickness.eventually_lt_const hε,
    r.smallDeformation.eventually_lt_const hε, r.smallLocal.eventually_lt_const hε]
    with k w hN hM hL hh hMN hNLh hlocal
  exact ⟨w, hb (w.scale hlo hδ j) ⟨rfl, rfl, rfl, rfl, rfl⟩ w
    hN hM hL hh hMN hNLh hlocal⟩

end Observation

/-- The microscopic observation problem for the cosine. The variance V
is fixed with the test before the macroscopic scales are selected. -/
def CosineObservationTables (Δ : ℝ) (μ : FieldLaw) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) → ∃ V : ℝ,
    Observation.TableBound Δ (fun N h =>
      observationAttenuation Δ V N * cosineVariation Δ μ f h)

end UniqueCFT
end
