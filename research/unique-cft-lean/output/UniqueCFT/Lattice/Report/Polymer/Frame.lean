module

public import UniqueCFT.Lattice.Report.Polymer.Mobile
public import UniqueCFT.Lattice.Report.Polymer.Single
public import UniqueCFT.Lattice.Report.Polymer.Physical
public import UniqueCFT.Lattice.Report.Speed.Trial
import Mathlib.Tactic.Linarith

/-! The sampled hidden-cell model for an honest step. Ordered source
increments and changes of the displayed likelihood become separate
families of light gates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open Response.Block (owner owner_mem owner_eq)
open Seam (cell)
open Entropy (Pattern)
open Radial.Step (input)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j k : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} {r C δ ε : ℝ} {I J T : Finset Site}

abbrev Cell (A : Type) (s n : ℕ) (i : Site) :=
  Pattern (cell (s*n) i) × (↥(cell n i) → A)

abbrev Cells (A : Type) (s n : ℕ) := HiddenState (Cell A s n)

abbrev Recipe (A : Type) (n : ℕ) := Response.Block.Table n A → A → ℂ

structure Frame (D : Radial.Step P n w a) (s : ℕ) where
  W : Allowed P s
  Y : Allowed P (s*n)
  step : D.Realized W Y
  odd : Odd n

namespace Frame

variable (F : Frame D s)

abbrev system := F.step.1.hidden F.odd a

def reader (D : Radial.Step P n w a) (s : ℕ) :
    Reader n P.menu.A (Cell P.menu.A s n) :=
  fun i x => x.2 ⟨i,owner_mem D.positive i⟩

def localTable {A : Type} (i : Site) (x : Cell A s n i) : Response.Block.Table n A :=
  x.2 ∘ Formula.offset n i

def reference : Recipe P.menu.A n :=
  fun t b => (D.logLetter t b (F.W.radial w a) : ℂ)

def base (j : ℕ) : Density P.menu.A (Cell P.menu.A s n) :=
  F.system.density (box (j+3))

theorem enclosing {i : Site} (hi : i ∈ box j) : around i 3 ⊆ box (j+3) := by
  intro z hz
  have ht := IsingI.Harnack.radius_triangle z i 0
  rw [sub_zero,sub_zero] at ht
  have := mem_box_iff_latticeRadius_le.mp hi
  have := mem_around.mp hz
  apply mem_box_iff_latticeRadius_le.mpr
  omega

theorem base_reference (j : ℕ) : Density.Reference (F.base j) (box j) :=
  F.system.density_reference (fun _ hi => enclosing hi)

def scoreDelta (D : Radial.Step P n w a) (j : ℕ) (f : (Site → P.menu.A) → ℂ) (x : Cells P.menu.A s n) :=
  score f a (input n j) (collect (reader D s) (input n j) a x)

def recipeDelta (g : Recipe P.menu.A n) (i : Site) (b : P.menu.A)
    (x : Cell P.menu.A s n i) := g (localTable i x) b - F.reference (localTable i x) b

def shiftWeight (j : ℕ) (f : (Site → P.menu.A) → ℂ) (g : Recipe P.menu.A n) :
    Density P.menu.A (Cell P.menu.A s n) :=
  (fun _ x => Complex.exp (scoreDelta (D := D) j f x)) *
    Gate.readings (box j) (F.recipeDelta g)

def model (j : ℕ) (f : (Site → P.menu.A) → ℂ) (g : Recipe P.menu.A n) :=
  F.base j * F.shiftWeight j f g

theorem built (j : ℕ) (hn : 16 ≤ n) (hr : 1 < r) (hC : 0 ≤ C) (hp : Gate.Price n r C)
    (hd : δ ≤ 1/2) (he : 0 ≤ ε) (he' : ε ≤ 1)
    {f : (Site → P.menu.A) → ℂ} (hf : ∃ t < δ, Controlled r f t)
    {g : Recipe P.menu.A n} (hg : ∀ t b, ‖g t b - F.reference t b‖ ≤ ε) :
    Gate.Built (F.shiftWeight j f g) (4*(C*δ) + Gate.factor*ε) := by
  obtain ⟨_,ht,hf⟩ := hf
  exact (Gate.mobile_built (reader D s) a (n*(j+2)) hn hr hC hp hf ht hd).product
    (Gate.singles (box j) (F.recipeDelta g) he he' (fun _ b _ => hg _ b))

end Frame

end UniqueCFT.Report.Polymer
end
