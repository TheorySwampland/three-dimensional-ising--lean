module

public import UniqueCFT.Lattice.Strip.Window.Density.Approximation
public import UniqueCFT.Lattice.Strip.Window.Dual
public import UniqueCFT.Lattice.Strip.Window.Comparison.Proof
public import UniqueCFT.Lattice.Strip.Window.Keep.Trial

/-! The outer commutant comparison on nested physical windows.
The expanded cores accommodate comparison words. The observables
under test act on the original pair of finite records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Planar QFTModel.Ising3D
open Coupling (globalGerm)

namespace Germ

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {A B : Set ℂ} {u v i j : Planar.Patch} {P : ℕ → Pair}

theorem outer_of_words
    (hA : closure A ⊆ u.core) (hB : closure B ⊆ v.core)
    (hu : closure u.window ⊆ i.core) (hv : closure v.window ⊆ j.core)
    (hd : Disjoint (closure i.window) (closure j.window))
    {V : ℕ → Finset PlaneSite}
    (hvol : ∀ n, i.windowSites r.limit.1 n ∪ j.windowSites r.limit.1 n ⊆ V n)
    (hV : Exhausts a V)
    (ha : ∀ n, (P n).first ⊆ (Buffer.pair r.limit.1 i j hd n).first)
    (hb : ∀ n, (P n).second ⊆ (Buffer.pair r.limit.1 i j hd n).second)
    (hw : let L := Density.apparatus r i j hd hvol hV
      Kosaki.ExteriorWordsOn L.compare (exteriorGenerators r A B) (Keep.tests ha hb)) :
    let D := Records.ofRealization r
    OuterTrials (fun n => (P n).restricted ν (V n)) (vacuum globalGerm μ.toMeasure)
      (D.net i.window) (D.net j.window) := by
  let L := Density.apparatus r i j hd hvol hV
  let := L.separable
  have hdens := Density.approximation r i j hd hvol hV
  apply outer_restrict ha hb (fun n => (L.buffer n).contain)
  apply OuterTrialsOn.of_commutant L.trace L.coupled.coupling.contractive
    L.coupled.coupling.asymptotic_inner L.strong_vacuum hdens hw
  intro x hx
  exact Comparison.of_stages r hu hv hd hvol hV hdens (exterior_centralizer hA hB hx)

end Germ


end UniqueCFT.StripWindow
end
