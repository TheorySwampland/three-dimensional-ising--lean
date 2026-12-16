module

public import UniqueCFT.Lattice.Strip.Window.Keep.Relabel
public import UniqueCFT.Lattice.Strip.Window.ActualExterior

/-! The two observed copies always read the whole finite volume. The
same sequence of field couplings thus gives identical scalar observations
for both choices of the pair of inner windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Kosaki Filter QFTModel.Ising3D

set_option synthInstance.maxSize 1024

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {P Q : ℕ → Pair} (b : ∀ n, Buffer (Q n))
    (hV : Exhausts a (fun n => (b n).volume))
    (ha : ∀ n, (P n).first ⊆ (Q n).first)
    (hb : ∀ n, (P n).second ⊆ (Q n).second)

abbrev smallBuffer (n : ℕ) := Keep.smaller (b n) (ha n) (hb n)

theorem compare_smaller (n : ℕ) (x : Plane μ) :
    Keep.relabel (b n) (ha n) (hb n) ν
      ((actual r (smallBuffer b ha hb) hV).compare n x) = (actual r b hV).compare n x := by
  refine Keep.compare_reindex
    (actual r (smallBuffer b ha hb) hV).coupled.coupling
    (actual r b hV).coupled.coupling rfl n (Keep.relabel (b n) (ha n) (hb n) ν) ?_ x
  intro u
  exact congrArg (draw (UniqueCFT.Transfer.Copies.product r.measure) n (b n).volume).lift
    (Keep.relabel_read (b n) (ha n) (hb n) ν u)

theorem small_exterior_words {A B : Set ℂ}
    (hA : Within a (fun n => (P n).first) A)
    (hB : Within a (fun n => (P n).second) B) :
    ExteriorWords (actual r (smallBuffer b ha hb) hV).compare (exteriorGenerators r A B) :=
  actual_exterior_words r (k := id) tendsto_id (smallBuffer b ha hb) hV hA hB

end UniqueCFT.StripWindow.Germ
end
