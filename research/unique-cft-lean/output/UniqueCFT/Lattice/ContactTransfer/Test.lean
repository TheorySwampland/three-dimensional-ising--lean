module

public import UniqueCFT.Lattice.ContactTransfer.Pair
public import UniqueCFT.Lattice.ContactTransfer.Inner
public import UniqueCFT.Lattice.Strip.Window.Average
import Mathlib.Tactic.Linarith

/-! Recovery for the positive reading and localization for the negative
reading of one probe. Box thresholds and subsequences may depend on the
observation frame. The common lower bound for the resulting conditional
information is zero, even when the two readings grow with the scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Partition StripWindow PulseWord.Algebra
open QFTModel.Ising3D Filter MeasureTheory Metric Set
open scoped Topology ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A D Q X : VonNeumannAlgebra H}
    {r u v y : ℝ} {P : Set ℂ} {T : ℕ → Set ℂ} {s N : ℕ → ℝ}

/-- The full positive-distance comparison at the larger reading. -/
def testPair (P : Set ℂ) (T : ℕ → Set ℂ) (N : ℕ → ℝ) (ω : Circle × ℂ) (n : ℕ) : Pair :=
  pair (magnify (N n) P) (T n) ω

/-- Strong recovery of the positive reading, and weak localization and
finiteness of the smaller reading. No convergence of any entropy or
conditional information is assumed. -/
structure ProbeTrials (Ω : H) (A D Q : VonNeumannAlgebra H)
    (P : Set ℂ) (T : ℕ → Set ℂ) (N s : ℕ → ℝ) : Prop where
  joint : ∀ᵐ ω ∂law, Recovers (testPair P T N ω) Ω A Q
  disk : ∀ᵐ ω ∂law, Recovers (diskPair P N s ω) Ω D A
  outer : ∀ z, mutualInfo Ω D A < z → ∃ D' A' : VonNeumannAlgebra H,
    FiniteInfo Ω D' A' ∧ mutualInfo Ω D' A' < z ∧
      ∀ᵐ ω ∂law, Locates (diskPair P N s ω) Ω D' A'

/-- Exact localization is also sufficient. The main transfer allows
arbitrarily small enlargements of the negative reading. -/
theorem ProbeTrials.exact (ν : CriticalState) (hΩ : ‖Ω‖ = 1)
    (ha : Window P) (hi : closure P ⊆ openWing r u v) (hr : 0 < r)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (hj : ∀ᵐ ω ∂law, Recovers (testPair P T N ω) Ω A Q)
    (hd : ∀ᵐ ω ∂law, Recovers (diskPair P N s ω) Ω D A)
    (ho : ∀ᵐ ω ∂law, Locates (diskPair P N s ω) Ω D A) :
    ProbeTrials Ω A D Q P T N s := by
  obtain ⟨_,hb⟩ := controlled_disk ν ha hi hr hs hN
  obtain ⟨ω,hω⟩ := hd.exists
  exact ⟨hj,hd,fun _ hz => ⟨D,A,hω.integrable hΩ (hb ω),hz,ho⟩⟩

theorem ProbeTrials.finite_disk (ht : ProbeTrials Ω A D Q P T N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (had : Apart A D) (ha : Window P) (hi : closure P ⊆ openWing r u v)
    (hr : 0 < r) (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop) :
    FiniteInfo Ω A D := by
  obtain ⟨_,hb⟩ := controlled_disk ν ha hi hr hs hN
  obtain ⟨ω,hω⟩ := ht.disk.exists
  have hf : FiniteInfo Ω D A := hω.integrable hΩ (hb ω)
  exact hf.swap hΩ had.symm

theorem ProbeTrials.difference (ht : ProbeTrials Ω A D Q P T N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (had : Apart A D) (ha : Window P) (hi : closure P ⊆ openWing r u v)
    (hr : 0 < r) (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (hx : X ≤ A) (hf : FiniteInfo Ω X Q)
    (hy : y < mutualInfo Ω X Q - mutualInfo Ω A D) :
    ∀ᵐ ω ∂law, ∀ᶠ n in atTop, y <
      (testPair P T N ω n).cost ν - (diskPair P N s ω n).cost ν := by
  obtain ⟨_,hb⟩ := controlled_disk ν ha hi hr hs hN
  rw [mutual_swap hΩ had] at hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  obtain ⟨q,hq,hq'⟩ := exists_between ((lt_sub_iff_add_lt).mp hz')
  have hq'' : mutualInfo Ω D A < q-y := by linarith
  obtain ⟨D',A',hf',hupper,ho⟩ := ht.outer _ hq''
  filter_upwards [ht.joint,ho] with ω hj ho
  have h1 := (hj.mono hx le_rfl).lower_of_finite ν hf hq'
  have h2 := upper_of_integrable ν hΩ (hb ω) ho hf' hupper
  filter_upwards [h1,h2] with n hn hn'
  linarith only [hn,hn']

/-- Pass the difference to any sampled majorant whose negative part is
uniformly bounded. No domination of its positive part is used. -/
theorem ProbeTrials.average_lower (ht : ProbeTrials Ω A D Q P T N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (had : Apart A D) (ha : Window P) (hi : closure P ⊆ openWing r u v)
    (hr : 0 < r) (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (hx : X ≤ A) (hf : FiniteInfo Ω X Q)
    {F : ℕ → Circle × ℂ → ℝ} (hint : ∀ n, Integrable (F n) law)
    (hn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ F n ω)
    (hle : ∀ᶠ n in atTop, ∀ ω,
      (testPair P T N ω n).cost ν - (diskPair P N s ω n).cost ν ≤ F n ω)
    (hy : y < mutualInfo Ω X Q - mutualInfo Ω A D) :
    ∀ᶠ n in atTop, y < ∫ ω, F n ω ∂law := by
  refine StripWindow.average_lower hint
    (hn.mono fun _ he => Eventually.of_forall he) ?_ hy
  intro z hz
  filter_upwards [ht.difference ν hΩ had ha hi hr hs hN hx hf hz] with ω hω
  filter_upwards [hω,hle] with n h₁ h₂
  exact h₁.trans_le (h₂ ω)

end UniqueCFT.ContactTransfer
end
