module
public import StressTensor.Local.Remote.Support

/-! The outer test vanishes on the masked inner box and reads exactly
the translated field, even for overlapping magnetic test functions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable (ν : CriticalState) (z : ℝ → NormalizationFactor)
    {M L : ℕ} {R : ℕ → ℝ} {s : ℕ → ℕ} {x : ℕ → Site} {δ : ℝ}
    {y : Point 2} {f : RealTest}

variable (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y)) (hML : M < L)

include hR hs hratio hδ hx hML

theorem sensor_vanishes
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    ∀ᶠ n in atTop, ∀ i : ↥(Grid.Box (s n) L), i.val ∈ Grid.Box (s n) M →
      sensor ν z f (R n) (x n) (s n) L i = 0 := by
  filter_upwards [eventually_annulus hR hs hratio hδ hx hML hf] with n hn i hi
  have he : f (latticePoint (R n)⁻¹ (i.val + x n)) = 0 :=
    by_contra fun h => (hn _ h).1 hi
  rw [sensor_apply, he, mul_zero, zero_div]

theorem sensor_reads
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    ∀ᶠ n in atTop, ∀ σ : SpinConfiguration,
    ⟪sensor ν z f (R n) (x n) (s n) L,
      Affine.rawSignal (Grid.Box (s n) L) (Affine.strength ν (s n)) σ⟫ =
      (z (R n)⁻¹ : ℝ) * rawMagnetization (R n)⁻¹ (fun i => σ (i - x n)) f := by
  filter_upwards [eventually_annulus hR hs hratio hδ hx hML hf,
    hR.eventually (eventually_gt_atTop 0), hs.eventually (eventually_gt_atTop 0)]
    with n hn hr hsn σ
  exact sensor_signal ν z hr hsn (fun _ hi => by_contra fun he => hi (hn _ he).2) σ

theorem sensor_product {m : ℕ} {g : Fin m → RealTest}
    (hg : ∀ j, tsupport (g j : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    ∀ᶠ n in atTop, ∀ σ : SpinConfiguration,
    (∏ j, ⟪sensor ν z (g j) (R n) (x n) (s n) L,
      Affine.rawSignal (Grid.Box (s n) L) (Affine.strength ν (s n)) σ⟫) =
      Unit.magnetic z g (R n) (fun i => σ (i - x n)) := by
  filter_upwards [eventually_all.mpr fun j =>
    sensor_reads ν z hR hs hratio hδ hx hML (hg j)] with n hn σ
  exact Finset.prod_congr rfl fun j _ => hn j σ

end StressTensor.Local.Remote
end
