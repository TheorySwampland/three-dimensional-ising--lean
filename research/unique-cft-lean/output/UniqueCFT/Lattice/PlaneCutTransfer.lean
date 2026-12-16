module

public import UniqueCFT.Lattice.PlaneMixedLimit
public import UniqueCFT.Lattice.PlaneCutLimit
public import UniqueCFT.Lattice.Record.Split

/-!
# Removing the cut after separated variational comparisons

The open separator may be a finite union of disks. Its two retained
sides carry separate classical records. Once the four fixed-width
comparisons are known, the limit in mesh and the limit in cut width
agree for the original measurement, including for an unbounded second
endpoint approximated by finite sets.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Separator

open Filter Entropy Record
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {P Q : Set ℂ} {D : ℝ} (s : Separator P Q D)
    {a : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {A B W : ℕ → Finset PlaneSite}
    {J : Type*} {m : Filter J} [m.NeBot] {δ q : J → ℝ}

theorem tendsto_conditioned (ν : CriticalState) (e : Endpoint) (hD : 0 < D)
    (ha : Tendsto a atTop (𝓝 0)) (ha₀ : ∀ᶠ n in atTop, 0 < a n)
    (hδ : Tendsto δ m (𝓝 0)) (hδ₀ : ∀ᶠ j in m, 0 < δ j)
    (hregion : ∀ᶠ n in atTop, (∀ i ∈ A n, a n • Sweep.position (ω n) i ∈ P) ∧
      (∀ i ∈ B n, a n • Sweep.position (ω n) i ∈ Q) ∧
      Disjoint (W n) (A n) ∧ Disjoint (W n) (B n))
    (htests : ∀ᶠ j in m, FourComparisons e ν A
      (fun n => s.leftSites (δ j) (a n) (ω n) (W n)) B
      (fun n => s.rightSites (δ j) (a n) (ω n) (W n)) (q j)) :
    ∃ x : ℝ, Tendsto (fun n => e.conditioned (planeLaw ν) (W n) (A n) (B n)) atTop (𝓝 x) ∧
      Tendsto q m (𝓝 x) := by
  apply tendsto_of_recordCut (ω := ω)
    (L := fun j n => s.leftSites (δ j) (a n) (ω n) (W n))
    (R := fun j n => s.rightSites (δ j) (a n) (ω n) (W n))
    (E := fun j n => s.bandSites (δ j) (a n) (ω n) (W n))
    ν e s.cover hD ha ha₀ hδ (hδ₀.mono (fun _ h => h.le))
  · refine Eventually.of_forall fun j => ?_
    filter_upwards [hregion] with n hn
    exact s.recordCut hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 (δ j)
  · filter_upwards [htests, hδ₀, hδ.eventually_le_const hD] with j hj hj₀ hjD
    refine hj.limits (M := Metric.diam s.region) (ω := ω) hj₀ ha ha₀ ?_
    filter_upwards [hregion] with n hn
    exact s.planeSeparated (W n) hn.1 hn.2.1 hj₀ hjD

/-- If a continuum argument gives a candidate value for the positive
widths, it is also the unique limit of the uncut lattice readings. -/
theorem tendsto_conditioned_of_value (ν : CriticalState) (e : Endpoint) (hD : 0 < D)
    (ha : Tendsto a atTop (𝓝 0)) (ha₀ : ∀ᶠ n in atTop, 0 < a n)
    (hδ : Tendsto δ m (𝓝 0)) (hδ₀ : ∀ᶠ j in m, 0 < δ j)
    (hregion : ∀ᶠ n in atTop, (∀ i ∈ A n, a n • Sweep.position (ω n) i ∈ P) ∧
      (∀ i ∈ B n, a n • Sweep.position (ω n) i ∈ Q) ∧
      Disjoint (W n) (A n) ∧ Disjoint (W n) (B n))
    (htests : ∀ᶠ j in m, FourComparisons e ν A
      (fun n => s.leftSites (δ j) (a n) (ω n) (W n)) B
      (fun n => s.rightSites (δ j) (a n) (ω n) (W n)) (q j))
    {v : ℝ} (hv : Tendsto q m (𝓝 v)) :
    Tendsto (fun n => e.conditioned (planeLaw ν) (W n) (A n) (B n)) atTop (𝓝 v) := by
  obtain ⟨x, hx, hx'⟩ := s.tendsto_conditioned ν e hD ha ha₀ hδ hδ₀ hregion htests
  exact (tendsto_nhds_unique hx' hv) ▸ hx

end UniqueCFT.Narrow.Separator
end
