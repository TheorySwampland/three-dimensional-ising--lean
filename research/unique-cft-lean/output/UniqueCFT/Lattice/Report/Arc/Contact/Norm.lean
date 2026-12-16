module

public import UniqueCFT.Lattice.Report.Arc.Contact.Operator
public import UniqueCFT.Lattice.Report.Arc.Contact.Compose

/-! A change to a symmetric representative of a marked leg has
vanishing effect on the interior after both scale factors are
restored, including a fixed shift of the scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling Filter
open scoped TensorProduct Topology Classical

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A B Y H U : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup U] [Module ℝ U]
    {b : Null.Base A} {D : Differential A B}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {V : Local B Y}
    {n : ℕ} {L : Local B Y →ₗ[B] Mark B H}

theorem interior_compare (hn : 2 ≤ n) (c : Null.Base B)
    (hr : RegularEnergy w a (D.project.toLinearMap.rTensor _ q))
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended c w a (D.project.toLinearMap.rTensor _ q), L F = 0)
    {M M' : Mark A U →ₗ[A] Local A Y}
    (hM : ∀ u, M u - M' u ∈ extended b w a q)
    (E : X →ₗ[ℝ] Mark A U) (G : Mark B H →ₗ[ℝ] Z)
    (C : Z →L[ℝ] Z) (T : X →L[ℝ] X) (d i j : ℕ) (x : X) :
    Tendsto (fun k : ℕ =>
      (C^(k+i+j)) (G (L (Far.interior D M (E ((T^(k+i+j)) x)) V (taper hn (k/(d+1)+i) 0)))) -
      (C^(k+i+j)) (G (L (Far.interior D M' (E ((T^(k+i+j)) x)) V (taper hn (k/(d+1)+i) 0)))))
      atTop (𝓝 0) := by
  have ht := rapid_compose (fun k => Far.interiorSlot D M V L E G hn k -
    Far.interiorSlot D M' V L E G hn k)
    (interior_operator hn c hr hV hL hz hM E G) hn C T d i j x
  simpa only [sub_apply,Far.interiorSlot_apply,map_sub] using ht

end UniqueCFT.Report.Arc.Contact
end
