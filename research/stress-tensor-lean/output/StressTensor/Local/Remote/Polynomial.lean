module

public import StressTensor.Local.Remote.Report
public import StressTensor.Local.Remote.Reading

/-! Exact removal of exterior detector noise for a finite labelled
magnetic product. Repetitions of a test and overlapping supports are
allowed, including the empty product. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Observation
open StressTensor.Affine (Space rawSignal)
open scoped Topology RealInnerProductSpace

variable {D T : Finset Site} {ι : Type*} [DecidableEq ι]

theorem polynomial_exterior {q : ι → Space T}
    (hq : ∀ j, ∀ i : ↥T, i.val ∈ D → q j i = 0) (J : Finset ι) :
    Exterior D (Ward.polynomial q J) := by
  intro x y
  exact Ward.polynomial_congr_inner q (fun j => Ward.select_outside (hq j) x y) J

theorem polynomial_report (ν : CriticalState) (b : Site → ℝ) (u : Site → Point 2)
    (γ : Site → ℝ) (I : Finset Site) (hDT : D ⊆ T) {q : ι → Space T}
    (hq : ∀ j, ∀ i : ↥T, i.val ∈ D → q j i = 0) (J : Finset ι) :
    (∫ σ, Affine.meanScore ν D b u γ (Ward.mask D I) σ *
      (∏ j ∈ J, ⟪q j,rawSignal T b σ⟫) ∂ν.val.toMeasure) =
      ∫ y, Affine.score ν D b u γ (readProjection (embed hDT) y) *
        (Mixture.density (Affine.prior ν T) (Affine.signal T (visible D I b)) y *
          Ward.polynomial q J y) ∂stdGaussian (Space T) := by
  have hw := Ward.polynomial_wick q J
  simpa only [hw.recover] using report ν b u γ I hDT hw.cont.measurable
    (polynomial_exterior hq J) hw.l2

theorem magnetic_report (ν : CriticalState) (z : ℝ → NormalizationFactor)
    {m M L : ℕ} {R : ℕ → ℝ} {s : ℕ → ℕ} {x : ℕ → Site} {δ : ℝ}
    {y : Point 2} {f : Fin m → RealTest}
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y)) (hML : M < L)
    (hf : ∀ j, tsupport (f j : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    ∀ᶠ n in atTop, ∀ (u : Site → Point 2) (γ : Site → ℝ) (I : Finset Site),
      let b := Affine.strength ν (s n)
      let D := Grid.Box (s n) M
      let T := Grid.Box (s n) L
      let q := fun j => sensor ν z (f j) (R n) (x n) (s n) L
      (∫ σ, Affine.meanScore ν D b u γ (Ward.mask D I) σ *
        Unit.magnetic z f (R n) (fun i => σ (i - x n)) ∂ν.val.toMeasure) =
        ∫ t, Affine.score ν D b u γ (readProjection (embed (box_subset (s n) hML.le)) t) *
          (Mixture.density (Affine.prior ν T) (Affine.signal T (visible D I b)) t *
            Ward.polynomial q Finset.univ t) ∂stdGaussian (Space T) := by
  filter_upwards [eventually_all.mpr (fun j =>
    sensor_vanishes ν z hR hs hratio hδ hx hML (hf j)),
    sensor_product ν z hR hs hratio hδ hx hML hf] with n hn hp u γ I
  simpa only [hp] using polynomial_report ν (Affine.strength ν (s n)) u γ I
    (box_subset (s n) hML.le) (q := fun j => sensor ν z (f j) (R n) (x n) (s n) L)
    hn Finset.univ

end StressTensor.Local.Remote
end
