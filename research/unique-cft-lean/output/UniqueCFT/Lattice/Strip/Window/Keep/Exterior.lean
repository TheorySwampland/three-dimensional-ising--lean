module

public import UniqueCFT.Lattice.Strip.Window.Keep.Actual
public import UniqueCFT.Lattice.Strip.Window.Keep.Trial
public import UniqueCFT.Entropy.Kosaki.KeepTransport

/-!
# The exterior generators only require the original supports

Construct the operators first in the chart of the original windows.
The same observed volume then permits an isometric regrouping into
the larger chart used for the density approximation. Commutation is
required only for matrices amplified from the original windows.
-/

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

theorem actual_exterior_words_on {A B : Set ℂ}
    (hA : Within a (fun n => (P n).first) A)
    (hB : Within a (fun n => (P n).second) B) :
    ExteriorWordsOn (actual r b hV).compare (exteriorGenerators r A B) (Keep.tests ha hb) := by
  refine (small_exterior_words r b hV ha hb hA hB).transport
    (fun n => Keep.relabel (b n) (ha n) (hb n) ν) (compare_smaller r b hV ha hb) ?_
  rintro n _ ⟨X,rfl⟩
  exact ⟨X,Keep.relabel_act (b n) (ha n) (hb n) ν X⟩

end UniqueCFT.StripWindow.Germ
end
