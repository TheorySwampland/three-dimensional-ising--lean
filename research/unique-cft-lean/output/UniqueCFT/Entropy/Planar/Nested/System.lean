module

public import UniqueCFT.Entropy.Planar.Nested.Invariant
public import UniqueCFT.Entropy.Planar.Basis.Window
public import UniqueCFT.Entropy.Contact.SeamSystem

/-! Isotony of the individual reference stages. Both the update core
and the reference window can grow. The two reference laws are allowed
to differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set
variable {α ι : Type*} {m V F H C E I G : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)] {q p : α → ℝ}

theorem NestedRecords.update_mem (h : NestedRecords μ m V F H C E I G)
    (hq : Correction m F μ q) (hp : Correction m E μ p)
    (hr : Reference μ V F H q) (hs : Reference μ C E I p) :
    hp.op ∈ hq.stage V := by
  obtain ⟨D,hD,hd,he⟩ := h.local_change hq hp hr hs
  apply projection_mem_of_fixed hp.starProjection
  intro T hT x hx
  obtain ⟨y,rfl⟩ := hd x
  have hc : D (T y) = T (D y) := congrArg (fun a : Op (Space m μ) => a y)
    (VonNeumannAlgebra.mem_commutant_iff.mp hT _ hD)
  rw [← hc]
  exact (he _).mp (hq.exterior_invariant h.exterior h.outer h.gap h.local_gap h.outside
    hT ((he _).mpr hx))

theorem NestedRecords.stage_le (h : NestedRecords μ m V F H C E I G)
    (hq : Correction m F μ q) (hp : Correction m E μ p)
    (hr : Reference μ V F H q) (hs : Reference μ C E I p) :
    hp.stage C ≤ hq.stage V :=
  hp.stage_le.mpr ⟨h.update_mem hq hp hr hs,
    fun _ hx => hq.reading_mem (readings_mono h.inside hx)⟩

namespace System
variable (X : System m μ ι) {i j : ι}

theorem Split.joined {X : System m μ ι} (h : X.Split) (i : ι) :
    lpMeas ℂ ℂ m 2 μ ≤ lpMeas ℂ ℂ (X.record (X.window i) ⊔ X.record (X.core i)ᶜ) 2 μ := by
  have hj := (h.plane i).mono le_rfl (X.mono (X.inside i))
  rw [sup_comm]
  exact hj.lpMeas_le Fact.out (X.sub _) (X.sub _)

theorem regular_of_split (h : X.Split) (i : ι)
    (hr : Reference μ (X.record (X.window i)) (X.record (X.core i)ᶜ)
      (X.record (X.window i \ X.core i)) (X.q i))
    (he : ∀ N : ℕ, ∃ s : Fin N → Set α, (∀ j, MeasurableSet[X.record (X.window i)] (s j)) ∧
      (∀ j k, j ≠ k → Disjoint (s j) (s k)) ∧
      ∀ j t, MeasurableSet[X.record (X.core i)ᶜ] t → μ (t ∩ s j) = 0 → μ t = 0) :
    X.Regular i :=
  ⟨h.joined i,hr,he⟩

theorem stage_mono_of_reference (h : X.Split)
    (hi : Reference μ (X.record (X.window i)) (X.record (X.core i)ᶜ)
      (X.record (X.window i \ X.core i)) (X.q i))
    (hj : Reference μ (X.record (X.window j)) (X.record (X.core j)ᶜ)
      (X.record (X.window j \ X.core j)) (X.q j))
    (hc : X.core i ⊆ X.core j) (hw : X.window i ⊆ X.window j) :
    X.stage i ≤ X.stage j :=
  (X.nested h hc hw).stage_le (X.correction j) (X.correction i) hj hi

theorem stage_mono (h : X.Split) (hr : ∀ i, X.Regular i)
    (hc : X.core i ⊆ X.core j) (hw : X.window i ⊆ X.window j) :
    X.stage i ≤ X.stage j :=
  X.stage_mono_of_reference h (hr i).reference (hr j).reference hc hw

theorem stage_mono_of_inside (h : X.Split) (hr : ∀ i, X.Regular i)
    (hi : X.window i ⊆ X.core j) : X.stage i ≤ X.stage j :=
  X.stage_mono h hr ((X.inside i).trans hi) (hi.trans (X.inside j))

end System
end UniqueCFT.Entropy.Planar
end
