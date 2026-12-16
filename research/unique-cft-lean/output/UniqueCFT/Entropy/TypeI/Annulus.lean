module

public import UniqueCFT.Entropy.TypeI.Split

/-!
# Planar hypotheses for repairing a bounded hole

The region A may be unbounded. Three successive compact containments
allow the use of a thickened commutant estimate and a type I factor
between strictly separated planar boundaries.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open PulseWord.Algebra Set

/-- The closure of the smaller planar window fits strictly inside the larger one. -/
structure Inside (U V : Set ℂ) : Prop where
  isOpen : IsOpen U
  compact : IsCompact (closure U)
  sub : closure U ⊆ V

theorem Inside.subset {U V : Set ℂ} (h : Inside U V) : U ⊆ V :=
  subset_closure.trans h.sub

variable (M : Set ℂ → VonNeumannAlgebra H)

/-- An intermediate algebra may depend on all four windows. -/
def AnnularSplit : Prop :=
  ∀ {A K D W : Set ℂ}, IsOpen A → Inside K D → Inside D W → Inside W A →
    ∃ Q : VonNeumannAlgebra H, Nonempty (Split (M W) Q) ∧
      (M (A \ closure K)).commutant ≤ join (M D) Q.commutant

def LocalSplit : Prop :=
  ∀ {U V : Set ℂ}, IsOpen V → Inside U V → Nonempty (Split (M U) (M V))

def ThickDual : Prop :=
  ∀ {A K D W V : Set ℂ}, IsOpen A → Inside K D → Inside D W → Inside W V →
    Inside V A → (M (A \ closure K)).commutant ≤ join (M D) (M V).commutant

variable {M}

theorem Inside.intermediate {W A : Set ℂ} (hw : Inside W A) (ho : IsOpen A) :
    ∃ V : Set ℂ, Inside W V ∧ Inside V A := by
  obtain ⟨r, hr, hs⟩ := hw.compact.exists_cthickening_subset_open ho hw.sub
  have hb : closure (Metric.thickening r (closure W)) ⊆ Metric.cthickening r (closure W) :=
    closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
  exact ⟨Metric.thickening r (closure W),
    ⟨hw.isOpen,hw.compact,Metric.self_subset_thickening hr _⟩,
    Metric.isOpen_thickening,hw.compact.cthickening.of_isClosed_subset isClosed_closure hb,
    hb.trans hs⟩

theorem annularSplit (hs : LocalSplit M) (hd : ThickDual M) : AnnularSplit M := by
  intro A K D W ho hk hw ha
  obtain ⟨V,hv,hi⟩ := ha.intermediate ho
  exact ⟨_,hs hi.isOpen hv,hd ho hk hw hv hi⟩

end UniqueCFT.Entropy.TypeI
end
