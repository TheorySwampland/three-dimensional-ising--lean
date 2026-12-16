module

public import UniqueCFT.Lattice.Report.Specification
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Existence of a finite menu with full single-site specifications.
The unperturbed rule belongs to each admitted neighborhood. Every
admissible perturbation has a unique continuous version on all exterior
assignments, simultaneously for all target cells and all exhaustions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Annulus (core)
open Entropy (Pattern)
open scoped Topology Classical

def ExteriorBox.cube (i : Site) : ExteriorBox i where
  cells n := (around i n).erase i
  mono _ _ h := Finset.erase_subset_erase _ fun _ hx =>
    mem_around.mpr ((mem_around.mp hx).trans h)
  avoids _ := Finset.notMem_erase _ _
  covers j h := ⟨latticeRadius (j-i), Finset.mem_erase.mpr ⟨h, mem_around.mpr le_rfl⟩⟩

variable {ν : CriticalState} {p : NormalizationTest} {D : ℕ} {r R a δ : ℝ}

/-- The finite table is given its discrete topology and full σ-algebra. -/
def FullSpecification {A : Type} [Fintype A] (K : Site → Instrument A) (ν : CriticalState) : Prop :=
  let _ : MeasurableSpace A := ⊤
  let _ : TopologicalSpace A := ⊥
  ∀ i : Site, ∃ Q : Instrument.Version K ν.val i,
    (∀ s : ExteriorBox i, ∀ b, TendstoUniformly
      (fun n x => (Instrument.conditioned K ν.val (s.cells n) x (K i)).mass b)
      (fun x => (Q.kernel x).mass b) atTop) ∧
    ∀ P : Instrument.Version K ν.val i, P.kernel = Q.kernel

theorem fullSpecification_of_screens {A : Type} [Fintype A] {K : Site → Instrument A}
    (h : ∀ i : Site, ∀ s : ExteriorBox i, ∀ c : A, Instrument.Screens K ν.val s c) :
    FullSpecification K ν := by
  let _ : MeasurableSpace A := ⊤
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  intro i
  obtain ⟨c⟩ := ((K i).kernel (fun _ => false)).nonempty
  obtain ⟨Q, _⟩ := (h i (ExteriorBox.cube i) c).version
  refine ⟨Q, ?_, fun P => P.unique Q⟩
  intro s b
  obtain ⟨P, hp⟩ := (h i s c).version
  rw [← P.unique Q]
  exact hp b

theorem Design.self_perturbation (d : Design r R) (ν : CriticalState) (p : NormalizationTest)
    (a : ℝ) (hδ : 0 < δ) :
    (microscopic ν (core d.radius a)).mean (fun x =>
      (d.sensor.rule ν p a (core d.radius a) x).distance
        (d.sensor.rule ν p a (core d.radius a) x)) ≤ δ := by
  simpa [Law.distance] using hδ.le

/-- No auxiliary assumptions on a lattice scaling limit, a conditional
mixing rate or a magnetic field observation remain in this statement. -/
theorem exists_full_specification (ν : CriticalState) (p : NormalizationTest) :
    ∃ P : BlockScreen ν p Reach.rate, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ D : ℕ, a * (D : ℝ) = 1 →
      ∃ d ∈ P.choices, d.applies ν p P.V (Reach.rate / 196) P.slack a ∧
        ∀ S : Pattern (core d.radius a) → Law d.A,
          (microscopic ν (core d.radius a)).mean
            (fun x => (d.sensor.rule ν p a (core d.radius a) x).distance (S x)) ≤ P.slack →
          FullSpecification (Instrument.copies D (Instrument.onPattern S)) ν := by
  obtain ⟨P⟩ := exists_blockScreen ν p Reach.rate_pos
  refine ⟨P, ?_⟩
  filter_upwards [P.late_screens] with a ha D hd
  obtain ⟨⟨d, hmem, hh⟩, hs⟩ := ha D hd
  exact ⟨d, hmem, hh, fun S hS => fullSpecification_of_screens (hs d hmem hh S hS)⟩

end UniqueCFT.Report
end
