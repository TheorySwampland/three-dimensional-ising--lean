module

public import UniqueCFT.Lattice.Transfer.Sensor
public import UniqueCFT.Lattice.Transfer.RecordSpace
public import UniqueCFT.Lattice.Transfer.Diagonal

/-!
# Finite endpoint readings of the full limiting germ

Labels come from approximating events of the limiting record. They need
not be linear measurements of the spins on the plane.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Entropy.Kosaki
open QFTModel.Ising3D
open scoped Topology Classical

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {m : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : CriticalState} {Z : Ω → Ξ} {σ : ℕ → Ω → SpinConfiguration}
    {A B H : ℕ → Finset Site}

structure Endpoint (ν : CriticalState) (σ : ℕ → Ω → SpinConfiguration)
    (hZ : MeasurePreserving Z μ ρ) (A : ℕ → Finset Site) where
  label : ∀ m n, Pattern (A n) → Fin m → Bool
  event : ℕ → Set Ξ
  stable : ∀ᵐ ω ∂μ, ∀ l : ℕ, ∀ᶠ n in atTop,
    label l n (readPattern (A n) (σ n ω)) = fun i : Fin l => decide (Z ω ∈ event i)
  invisible : PrefixInvisible (Lp.compMeasurePreservingₗᵢ ℝ Z hZ)
    (fun n => readPattern (A n) ∘ σ n) (fun n => atom ν (A n)) label

theorem exists_endpoint [TopologicalSpace.SeparableSpace (Lp ℝ 2 ρ)]
    [(lpMeas ℝ ℝ m 2 ρ).HasOrthogonalProjection]
    (hm : m ≤ mΞ) (hZ : MeasurePreserving Z μ ρ)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    (h : GermLimit (Lp.compMeasurePreservingₗᵢ ℝ Z hZ) (lpMeas ℝ ℝ m 2 ρ)
      (fun n => spinSpace (hσ n) (A n))) :
    ∃ (k : ℕ → ℕ) (r : Endpoint ν (σ ∘ k) hZ (A ∘ k)), StrictMono k ∧
      ∀ i, MeasurableSet[m] (r.event i) := by
  have hlaw (n : ℕ) (F : Pattern (A n) → ℝ) :
      (∫ ω, F ((readPattern (A n) ∘ σ n) ω) ∂μ) = ∑ a, atom ν (A n) a * F a := by
    rw [← integral_record ν (A n) F, ← (hσ n).map_eq]
    exact (integral_map (hσ n).measurable.aemeasurable
      ((measurable_of_finite F).comp (reads_pattern _).measurable).aestronglyMeasurable).symm
  obtain ⟨k, label, s, hk, hs, ht, hi⟩ := GermLimit.exists_invisible_prefix hm hZ
    (fun n => measurable_record (hσ n) (A n)) h hlaw
  exact ⟨k, ⟨fun l n => prefixLabel label l (k n), s, ht, hi⟩, hk, hs⟩

variable {hZ : MeasurePreserving Z μ ρ}

def Endpoint.comp (r : Endpoint ν σ hZ A) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Endpoint ν (σ ∘ k) hZ (A ∘ k) where
  label l n := r.label l (k n)
  event := r.event
  stable := r.stable.mono fun _ h l => hk.eventually (h l)
  invisible := by
    intro i m hi hm f hf u x hu
    exact r.invisible (hk.comp hi) hm (f := f) hf hu

def Endpoint.labels (r : Endpoint ν σ hZ A) (s : Endpoint ν σ hZ B)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure) (m : ℕ) :
    Labels (Copies.product hσ) A B where
  P := Fin m → Bool
  Q := Fin m → Bool
  first := r.label m
  second := s.label m
  x z i := decide (Z z.1 ∈ r.event i)
  y z i := decide (Z z.2 ∈ s.event i)
  jointY z i := decide (Z z.1 ∈ s.event i)
  stable := by
    have h₁ : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
    have h₂ : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
    filter_upwards [h₁.quasiMeasurePreserving.ae r.stable, h₁.quasiMeasurePreserving.ae s.stable,
      h₂.quasiMeasurePreserving.ae s.stable] with z hr hs hs'
    filter_upwards [hr m, hs m, hs' m] with n hu hv hw
    exact ⟨hu, hw, hv⟩

theorem Endpoint.testsVanish (r : Endpoint ν σ hZ A) (s : Endpoint ν σ hZ B)
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    {g : CubicSeparation A B}
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z A g.wall ε))
    (hb : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ μ Z B g.wall ε)) :
    TestsVanish g (Copies.product hσ) := by
  intro ε hε
  have h₁ := decorrelation_of_sensors hZ hσ r.invisible ha
  have h₂ := decorrelation_of_sensors hZ hσ s.invisible hb
  obtain ⟨m, hm, hm'⟩ := ((h₁.eventually_test hε).and (h₂.eventually_test hε)).exists
  refine ⟨(r.labels s hσ m).reading, ?_⟩
  filter_upwards [hm, hm'] with n hn hn'
  have hrow (U V : Finset Site) : row (pair ν.val U V) = atom ν U :=
    funext fun a => row_pair ν.val V a
  rw [hrow, hrow]
  exact ⟨hn, hn'⟩

end UniqueCFT.Transfer
end
