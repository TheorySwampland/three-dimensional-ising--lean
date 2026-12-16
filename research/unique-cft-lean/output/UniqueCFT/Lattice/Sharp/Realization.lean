module

public import UniqueCFT.Lattice.Sharp.RealizationStep
public import UniqueCFT.Lattice.Transfer.TileWindow

/-!
# A common coupling for countably many tests and every report tile

The second extraction is independent of the region in which a window
is later used. Its limiting variable is a pointwise limsup of smooth
field coordinates supported inside that same tile.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Sharp
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private abbrev Index := ℕ × Site

private def width (i : Index) := 1 / ((i.1 : ℝ) + 1)

private theorem width_pos (i : Index) : 0 < width i := by unfold width; positivity

/-- Copied critical fields with both exact spin marginals and local
window limits. The test list is arbitrary and can be enlarged before
the common extraction. -/
theorem exists_tile_sample (hμ : IsSubsequentialScalingLimit ν p a μ) {ι : Type*}
    [Countable ι] (f : ι → RealTest) :
    ∃ (s : ℕ → ℕ) (spin : ℕ → Space → SpinConfiguration), StrictMono s ∧
      (∀ n, MeasurePreserving (spin n) (law μ) ν.val.toMeasure) ∧
      (∀ᵐ ω ∂law μ, ∀ i,
        Tendsto (fun n => normalizedMagnetization ν p (a (s n)) (spin n ω) (f i))
          atTop (𝓝 (ω.1 (f i)))) ∧
      ∀ V, Narrow.Germ.TileWindows ν p (a ∘ s) spin (law μ)
        ((localField V).comap Prod.fst) V := by
  choose g hg hsupp hbound using fun (i : Index) (m : ℕ) =>
    exists_tile_test ν p (width_pos i) i.2 (pow_pos (half_pos (tolerance_pos m)) 2)
  let allTests := Sum.elim f (fun j : Index × ℕ => g j.1 j.2)
  obtain ⟨s, spin, hs, hspin, ht⟩ := exists_spin_family hμ allTests
  let X (i : Index) (n : ℕ) (ω : Space) := windowSpin ν p (a (s n))
    (tile (a (s n)) (width i) i.2) (spin n ω)
  let Y (i : Index) (m : ℕ) (ω : Space) := ω.1 (g i m)
  have ha : IsVanishingMesh (a ∘ s) := ⟨fun n => hμ.1.1 _, hμ.1.2.comp hs.tendsto_atTop⟩
  have h (i : Index) (m : ℕ) : ∀ᶠ n in atTop,
      (law μ).real {ω | tolerance m ≤ dist (X i n ω) (Y i m ω)} ≤ tolerance m :=
    eventually_window_close ha hspin (tolerance_pos m) (hbound i m)
      (ht.mono fun _ hω => hω (.inr (i, m)))
  obtain ⟨t, ht', hdiag⟩ := exists_approximation_subsequence h
  refine ⟨s ∘ t, spin ∘ t, hs.comp ht', fun n => hspin (t n), ?_, ?_⟩
  · filter_upwards [ht] with ω hω
    exact fun i => (hω (.inl i)).comp ht'.tendsto_atTop
  · rintro V _ _ ⟨b, rfl⟩ k hv
    let i : Index := (b, k)
    refine ⟨fun ω => limsup (fun n => Y i n ω) atTop, ?_, hdiag i⟩
    have hm (n : ℕ) : Measurable[localField V] (fun x : TemperedField => x (g i n)) :=
      measurable_eval (hg i n) ((hsupp i n).trans (Set.Subset.trans subset_closure hv))
    exact (Measurable.limsup hm).comp (Measurable.of_comap_le le_rfl)

end UniqueCFT.Coupling

end
