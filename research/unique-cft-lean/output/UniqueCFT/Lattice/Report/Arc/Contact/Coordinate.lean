module

public import UniqueCFT.Lattice.Report.Arc.Contact.Zero

/-! Formulate the contact cancellation with the output coordinate and
the scalar projection kept separate. This lets one apply the estimate
without reducing the orthogonal projection inside the tensor product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling Filter
open scoped TensorProduct Topology Classical

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A B Y H U : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {b : Null.Base A} {D : Differential A B}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {r : B ⊗[ℝ] Space Y} {V : Local B Y}
    {n : ℕ} {L : Local B Y →ₗ[B] Mark B H}

theorem interior_coord (hn : 2 ≤ n) (c : Null.Base B)
    (hp : D.project.toLinearMap.rTensor _ q = r) (hr : RegularEnergy w a r)
    (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended c w a r, L F = 0)
    {M M' : Mark A U →ₗ[A] Local A Y}
    (hM : ∀ u, M' u - M u ∈ extended b w a q)
    (O : Local B Y →ₗ[ℝ] Z) (G : Mark B H →ₗ[ℝ] Z)
    (hO : ∀ X, O X = G (L X))
    (P : Mark B H →ₗ[B] Mark B U) (K : Mark B U →ₗ[ℝ] Z)
    (he : ∀ u m, O (Far.interior D M' u V (taper hn m 0)) =
      K (P (L (Far.interior D M' u V (taper hn m 0)))))
    (C : Z →L[ℝ] Z) (T : Module.End ℝ (Mark A U)) (d i j : ℕ) (x : Mark A U) :
    Tendsto (fun k : ℕ =>
      let X := Far.interior D M ((T^(k+i+j)) x) V (taper hn (k/(d+1)+i) 0)
      (C^(k+i+j)) (O X) - (C^(k+i+j)) (K (P (L X)))) atTop (𝓝 0) := by
  have hh (u m) : G (L (Far.interior D M' u V (taper hn m 0))) =
      K (P (L (Far.interior D M' u V (taper hn m 0)))) :=
    (hO _).symm.trans (he u m)
  simp only [hO]
  exact interior_zero (H := H) (U := U) (M := M) (M' := M') (b := b) (D := D)
    (w := w) (a := a) (q := q) (r := r) (L := L) (V := V) hn c hp hr hV hL hz hM
    G (K.comp (P.restrictScalars ℝ)) hh C T d i j x

end UniqueCFT.Report.Arc.Contact
end
