module

public import UniqueCFT.Lattice.Sharp.TraceScale
public import UniqueCFT.Lattice.Sharp.Cell
public import UniqueCFT.Lattice.Transfer.Signal

/-!
# Spin configurations and the actual cell coordinates

The report of a full spin configuration depends only on its pattern
on the sensed set. On each cell it is exactly a deterministic multiple
of the normalized magnetic sum on the underlying physical sites.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open QFTModel.Ising3D Entropy Observation

variable {κ : Type*} [DecidableEq κ] {S : Finset Site}

/-- Sites of a cell as a subset of the original lattice. -/
def cellSites (π : ↥S → κ) (k : κ) : Finset Site :=
  (cell π k).map (Function.Embedding.subtype fun i => i ∈ S)

theorem cellSites_card (π : ↥S → κ) (k : κ) :
    (cellSites π k).card = (cell π k).card := Finset.card_map _

theorem mem_cellSites (π : ↥S → κ) (k : κ) (i : Site) :
    i ∈ cellSites π k ↔ ∃ hi : i ∈ S, π ⟨i, hi⟩ = k := by
  rw [cellSites, Finset.mem_map]
  constructor
  · rintro ⟨⟨i, hi⟩, h, rfl⟩
    exact ⟨hi, (mem_cell π).mp h⟩
  · rintro ⟨hi, h⟩
    exact ⟨⟨i, hi⟩, (mem_cell π).mpr h, rfl⟩

/-- Magnetic integral of an indicator window in the original field
normalization. -/
def windowSpin (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (T : Finset Site) (σ : SpinConfiguration) :=
  a ^ 3 / normalization ν p a * ∑ i ∈ T, spinValue σ i

/-- The signal on a pattern, before addition of standard Gaussian noise. -/
def cellSignal (ν : CriticalState) (ℓ : ℝ) (π : ↥S → κ) : Pattern S → EuclideanSpace ℝ κ :=
  readout π (amplitude ν ℓ) (Gibbs.spin id)

/-- Read the same report from a larger finite spin configuration. -/
theorem cellSignal_restrict (ν : CriticalState) (ℓ : ℝ) (π : ↥S → κ)
    {V : Type*} (a : ↥S → V) (σ : V → Bool) :
    cellSignal ν ℓ π (σ ∘ a) = readout π (amplitude ν ℓ) (Gibbs.spin a) σ := rfl

theorem cellSignal_read (ν : CriticalState) (ℓ : ℝ) (π : ↥S → κ)
    (σ : SpinConfiguration) (k : κ) :
    cellSignal ν ℓ π (readPattern S σ) k =
      amplitude ν ℓ * (∑ i ∈ cellSites π k, spinValue σ i) /
        Real.sqrt (cellSites π k).card := by
  rw [cellSites_card, cellSites, Finset.sum_map]
  rfl

/-- Identification in magnetic units. The formula also holds for an
empty cell, which makes it usable before eventual surjectivity. -/
theorem cellSignal_window {ν : CriticalState} {p : NormalizationTest} {a : ℝ}
    (ha : 0 < a) (hN : 0 < normalization ν p a)
    (ℓ : ℝ) (π : ↥S → κ) (σ : SpinConfiguration) (k : κ) :
    cellSignal ν ℓ π (readPattern S σ) k =
      traceFactor ν p a ℓ (cellSites π k).card *
        windowSpin ν p a (cellSites π k) σ := by
  rw [cellSignal_read, traceFactor, windowSpin]
  field_simp

end UniqueCFT.Sharp

end
