module

public import UniqueCFT.Conformal.Modular.Table.Frame
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The countable matrix exhaustion and a cyclic vacuum already imply
separability of the ambient Hilbert space. -/

@[expose] public section
namespace UniqueCFT.Modular.Table

open TopologicalSpace Entropy.PulseWord.Algebra Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X : VonNeumannAlgebra H}

theorem separable_of_inner {p : ℕ → VonNeumannAlgebra H}
    (hp : Matrices atTop p P) (hc : Cyclic P Ω) : SeparableSpace H := by
  let V (n : ℕ) := (orbitMap (p n) Ω).range
  have hs (n : ℕ) : IsSeparable (V n : Set H) := by
    let : FiniteDimensional ℂ (V n) := (hp.factor n).orbit_finite Ω
    let : ProperSpace (V n) := FiniteDimensional.proper ℂ (V n)
    exact IsSeparable.of_subtype _
  have hd : Dense (⋃ n, (V n : Set H)) := by
    intro x
    refine closure_minimal ?_ isClosed_closure (hc x)
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, ht, _⟩ := (hp.inner Ω).approx _ A.property
    refine isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => subset_closure ?_)
    exact Set.mem_iUnion.mpr ⟨n, ⟨⟨b n, hb n⟩, rfl⟩⟩
  exact hd.isSeparable_iff.mp (IsSeparable.iUnion hs)

theorem Frame.separable (F : Frame Ω P Q X) : SeparableSpace H :=
  separable_of_inner F.reserve.matrix F.cyclic

end UniqueCFT.Modular.Table
