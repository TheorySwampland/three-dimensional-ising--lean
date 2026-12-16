module

public import UniqueCFT.Lattice.Transfer.Reading
public import UniqueCFT.Entropy.Transfer.Vanish

/-!
# Magnetic threshold observations

A countable family of weighted spin sums induces finite observations. Each
threshold is chosen away from atoms of the corresponding limiting variable.
Orthogonality to growing prefixes is the only condition on microscopic tests.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer QFTModel.Ising3D
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {Z : Copies μ ν} {A B : ℕ → Finset Site}

/-- Physical volume or area and magnetic normalization are part of the weights. -/
def magnetization {S : Finset Site} (w : ↥S → ℝ) (a : Pattern S) : ℝ :=
  ∑ x, w x * (if a x then 1 else -1)

theorem magnetization_read {S : Finset Site} (w : ↥S → ℝ) (σ : SpinConfiguration) :
    magnetization w (readPattern S σ) = ∑ x : ↥S, w x * spinValue σ x.val := rfl

/-- Convergence of the selected magnetic coordinates on both copies. -/
structure MagneticTrace (Z : Copies μ ν) (A : ℕ → Finset Site) where
  weight : ∀ n : ℕ, ℕ → ↥(A n) → ℝ
  cut : ℕ → ℝ
  first : Ω → ℕ → ℝ
  second : Ω → ℕ → ℝ
  limits : ∀ i, ∀ᵐ ω ∂μ,
    first ω i ≠ cut i ∧ second ω i ≠ cut i ∧
    Tendsto (fun n => magnetization (weight n i) (readPattern (A n) (Z.sample n ω).1))
      atTop (𝓝 (first ω i)) ∧
    Tendsto (fun n => magnetization (weight n i) (readPattern (A n) (Z.sample n ω).2))
      atTop (𝓝 (second ω i))

namespace MagneticTrace

def label (r : MagneticTrace Z A) (m n : ℕ) (a : Pattern (A n)) : Fin m → Bool :=
  fun i => decide (magnetization (r.weight n i) a < r.cut i)

private theorem threshold_stable {x : ℕ → ℝ} {y c : ℝ} (hne : y ≠ c)
    (ht : Tendsto x atTop (𝓝 y)) :
    ∀ᶠ n in atTop, decide (x n < c) = decide (y < c) := by
  rcases hne.lt_or_gt with h | h
  · filter_upwards [ht.eventually_lt_const h] with n hn
    simp [h, hn]
  filter_upwards [ht.eventually_const_lt h] with n hn
  simp [not_lt.mpr h.le, not_lt.mpr hn.le]

theorem stable (r : MagneticTrace Z A) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      r.label m n (readPattern (A n) (Z.sample n ω).1) =
        (fun i : Fin m => decide (r.first ω i < r.cut i)) ∧
      r.label m n (readPattern (A n) (Z.sample n ω).2) =
        (fun i : Fin m => decide (r.second ω i < r.cut i)) := by
  filter_upwards [ae_all_iff.mpr r.limits] with ω hω
  have ht (i : Fin m) := (threshold_stable (hω i).1 (hω i).2.2.1).and
    (threshold_stable (hω i).2.1 (hω i).2.2.2)
  filter_upwards [eventually_all.mpr ht] with n hn
  exact ⟨funext fun i => (hn i).1, funext fun i => (hn i).2⟩

def labels (r : MagneticTrace Z A) (s : MagneticTrace Z B) (m : ℕ) : Labels Z A B where
  P := Fin m → Bool
  Q := Fin m → Bool
  first := r.label m
  second := s.label m
  x ω i := decide (r.first ω i < r.cut i)
  y ω i := decide (s.second ω i < s.cut i)
  jointY ω i := decide (s.first ω i < s.cut i)
  stable := by
    filter_upwards [r.stable m, s.stable m] with ω hω hω'
    filter_upwards [hω, hω'] with n hn hn'
    exact ⟨hn.1, hn'.2, hn'.1⟩

/-- The test concerns only the record and the separating surface, even
though the desired conclusion compares the two distant records. -/
def InvisibleLimit (r : MagneticTrace Z A) (H : ℕ → Finset Site) : Prop :=
  Decorrelation (fun _ a => ν.val.toMeasure.real (cylinder a))
    (fun n => pair ν.val (A n) (H n)) (P := fun m => Fin m → Bool) r.label

variable [IsProbabilityMeasure μ]

theorem testsVanish {g : CubicSeparation A B} {r : MagneticTrace Z A}
    {s : MagneticTrace Z B} (hr : r.InvisibleLimit g.wall) (hs : s.InvisibleLimit g.wall) :
    TestsVanish g Z := by
  intro ε hε
  obtain ⟨m, hm, hm'⟩ := ((Decorrelation.eventually_test hr hε).and
    (Decorrelation.eventually_test hs hε)).exists
  refine ⟨(r.labels s m).reading, ?_⟩
  filter_upwards [hm, hm'] with n hn hn'
  have hrow (U V : Finset Site) :
      row (pair ν.val U V) = fun a => ν.val.toMeasure.real (cylinder a) :=
    funext fun a => row_pair ν.val V a
  rw [hrow, hrow]
  exact ⟨hn, hn'⟩

theorem density_limit {g : CubicSeparation A B} {r : MagneticTrace Z A}
    {s : MagneticTrace Z B} (hr : r.InvisibleLimit g.wall) (hs : s.InvisibleLimit g.wall) :
    ∃ (C : ℝ) (K : Lp ℝ 2 μ), 1 ≤ C ∧ DensityLimit (Z.draw ν A B) C K :=
  (testsVanish (g := g) hr hs).density_limit

end MagneticTrace
end UniqueCFT.Transfer
end
