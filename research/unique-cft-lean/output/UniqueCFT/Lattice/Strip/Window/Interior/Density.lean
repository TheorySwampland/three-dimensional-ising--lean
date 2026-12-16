module

public import UniqueCFT.Lattice.Strip.Window.Interior.FormAlgebra
public import UniqueCFT.Lattice.Strip.Window.Interior.Closure
public import UniqueCFT.Lattice.Strip.Window.Interior.Coordinates
public import UniqueCFT.Entropy.Planar.Net

/-! Strong-star density of the two real coordinates of every complex
local operator. Projection back to the real form is contractive, so a
single ampliation recovers both action and adjoint on the test list. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.RealForm

open Entropy Planar PulseWord.Algebra ContinuousLinearMap

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace E] [CompleteSpace H]
    (F : RealForm E H) {A : VonNeumannAlgebra H}
    {L : StarSubalgebra ℝ (E →L[ℝ] E)}
    {T : H →L[ℂ] H} {a : E →L[ℝ] E}

def hull (L : StarSubalgebra ℝ (E →L[ℝ] E)) : VonNeumannAlgebra H :=
  (dual (F.extension L)).commutant

theorem mem_hull_iff :
    T ∈ F.hull L ↔ T ∈ (F.extension L : Set (H →L[ℂ] H)).centralizer.centralizer := by
  rw [← SetLike.mem_coe, hull, VonNeumannAlgebra.coe_commutant, dual, VonNeumannAlgebra.coe_mk,
    StarSubalgebra.coe_centralizer, StarMemClass.star_coe_eq, Set.union_self]

theorem mem_hull (h : F.Extends T a) (ha : a ∈ L) : T ∈ F.hull L :=
  F.mem_hull_iff.mpr (Set.subset_centralizer_centralizer (F.mem_extension h ha))

theorem re_nearby (hT : T ∈ F.hull L) : Nearby L (F.re T) := by
  intro v ε hε
  obtain ⟨U,hU,h⟩ := Amplification.exists_close (F.mem_hull_iff.mp hT)
    (fun i : v => F.lift i.val) hε
  have hu : F.re U ∈ L := by
    simpa only [one_smul] using (show ∀ c : ℂ, F.re (c • U) ∈ L from hU) 1
  refine ⟨_,hu,fun z hz => ⟨(F.dist_proj _ _).trans_lt (h ⟨z,hz⟩).1,?_⟩⟩
  rw [← F.re_star, ← F.re_star]
  exact (F.dist_proj _ _).trans_lt (h ⟨z,hz⟩).2

theorem nearby (hT : T ∈ F.hull L) (i : Bool) : Nearby L (F.coord T i) := by
  cases i
  · exact F.re_nearby ((F.hull L).toStarSubalgebra.smul_mem hT (-Complex.I))
  · exact F.re_nearby hT

end UniqueCFT.StripWindow.Interior.RealForm
end
