module

public import UniqueCFT.Lattice.Report.BlockConditional
public import UniqueCFT.Lattice.Report.AllMesh
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Finite block conditional probabilities from the continuous
single-cell specification. This works even at a prescribed exterior
configuration of measure zero, along every finite exhaustion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open scoped Classical Topology

variable {I A : Type} {s : Finset I}

/-- An exhaustion of the complement of a finite region. -/
structure Outside (s : Finset I) where
  cells : ℕ → Finset I
  mono : Monotone cells
  avoids : ∀ n, Disjoint (cells n) s
  covers : ∀ j, j ∉ s → ∃ n, j ∈ cells n

def Outside.cube (s : Finset Site) : Outside s where
  cells n := box n \ s
  mono _ _ h := Finset.sdiff_subset_sdiff (fun _ hj =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hj).trans h))
    (Finset.Subset.refl s)
  avoids _ := Finset.disjoint_left.mpr fun _ hj => (Finset.mem_sdiff.mp hj).2
  covers j hj := ⟨latticeRadius j, Finset.mem_sdiff.mpr ⟨mem_box_iff_latticeRadius_le.mpr le_rfl, hj⟩⟩

variable [DecidableEq I]

def Outside.single (E : Outside s) (i : ↥s) : ExteriorBox i.val where
  cells n := E.cells n ∪ s.erase i.val
  mono _ _ h := Finset.union_subset_union (E.mono h) (Finset.Subset.refl _)
  avoids n := fun h => (Finset.mem_union.mp h).elim
    (fun hx => Finset.disjoint_left.mp (E.avoids n) hx i.property) (Finset.notMem_erase _ _)
  covers j hj := by
    by_cases h : j ∈ s
    · exact ⟨0, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hj,h⟩)⟩
    obtain ⟨n, hn⟩ := E.covers _ h
    exact ⟨n, Finset.mem_union_left _ hn⟩

namespace Instrument

variable [Fintype A] {K : I → Instrument A} {ν : ProbabilityMeasure SpinConfiguration}
    {Q : I → (I → A) → Law A}

/-- Conditional coordinates on the full table, obtained by taking
ordinary limits of finite exterior records. -/
def KernelLimit (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration)
    (Q : I → (I → A) → Law A) : Prop :=
  ∀ i, ∀ E : ExteriorBox i, ∀ x b, Tendsto
    (fun n => (conditioned K ν (E.cells n) x (K i)).mass b) atTop (𝓝 ((Q i x).mass b))

theorem exists_kernelLimit {K : Site → Instrument A} {ν : CriticalState}
    (h : FullSpecification K ν) :
    ∃ Q, KernelLimit K ν.val Q := by
  let _ : MeasurableSpace A := ⊤
  let _ : TopologicalSpace A := ⊥
  choose P hp using h
  exact ⟨fun i => (P i).kernel, fun i E x b => ((hp i).1 E b).tendsto_at x⟩

def entry (Q : I → (I → A) → Law A) (s : Finset I) (a : I → A) (z : Brook.Entry ↥s A) :=
  (Q z.1.val (overwrite s a z.2.1)).mass z.2.2

theorem entry_positive (Q : I → (I → A) → Law A) (s : Finset I) (a : I → A) :
    Brook.Positive (entry Q s a) := fun _ => Law.positive _ _

/-- The reference interior pattern only chooses the starting point
for the single-coordinate product. -/
def region (Q : I → (I → A) → Law A) (s : Finset I) (a : I → A) (anchor : ↥s → A) :
    Law (↥s → A) :=
  Brook.law (entry Q s a) (entry_positive Q s a) anchor

theorem KernelLimit.entries (h : KernelLimit K ν Q) (E : Outside s) (a : I → A) :
    Tendsto (fun n => finiteEntry K ν s (E.cells n) a) atTop (𝓝 (entry Q s a)) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨i,y,b⟩
  exact h i.val (E.single i) (overwrite s a y) b

theorem KernelLimit.block (h : KernelLimit K ν Q) (E : Outside s) (a : I → A)
    (anchor y : ↥s → A) :
    Tendsto (fun n => (blockLaw K ν s (E.cells n) a).mass y) atTop
      (𝓝 ((region Q s a anchor).mass y)) := by
  have hc := ((entry_positive Q s a).mass_analytic anchor y).continuousAt.tendsto
  apply (hc.comp (h.entries E a)).congr
  intro n
  exact congrArg (fun p : Law (↥s → A) => p.mass y)
    (block_reconstruction K ν (E.avoids n) a anchor)

theorem KernelLimit.block_mean (h : KernelLimit K ν Q) (E : Outside s) (a : I → A)
    (anchor : ↥s → A) (f : (↥s → A) → ℝ) :
    Tendsto (fun n => (blockLaw K ν s (E.cells n) a).mean f) atTop
      (𝓝 ((region Q s a anchor).mean f)) :=
  tendsto_finsetSum _ fun y _ => (h.block E a anchor y).mul_const (f y)

theorem KernelLimit.independent (h : KernelLimit K ν Q) (E : Outside s)
    (a : I → A) (x y : ↥s → A) : region Q s a x = region Q s a y := by
  ext b
  exact tendsto_nhds_unique (h.block E a x b) (h.block E a y b)

end Instrument
end UniqueCFT.Report
end
