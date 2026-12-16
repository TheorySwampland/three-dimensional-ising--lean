module

public import UniqueCFT.Analysis.Rigidity.Arc.Approximation
public import UniqueCFT.Analysis.Rigidity.Arc.RealSlice
public import UniqueCFT.Analysis.Rigidity.Arc.Pullback

/-! Use the finite-order matrix tests and approximation in the scalar
coordinate ring to construct a real field on the original base space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter Module MvPowerSeries
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R ι : Type} [CommRing R] [Fintype ι] {u : R →+* MvPowerSeries ι ℂ}
    {φ : R →+* Filter.Germ (𝓝 (0:ι → ℝ)) ℂ}

theorem relative_of_arcs (b : Basis ι ℝ E) (hu : PreservesConstants u)
    (hr : ∀ r : R, ∃ v : (ι → ℝ) → ℂ, φ r = ↑v ∧ ContDiffAt ℝ 1 v 0 ∧
      v 0 = constantCoeff (u r))
    {F : E → E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hF : ContDiffAt ℝ 1 F 0) (hz : F 0 = 0)
    (h₀ : HasFDerivAt F (0 : E →L[ℝ] E) 0)
    (hp : ∀ v : E, v ≠ 0 → 0 < B v v)
    {f : ι → R} {D : ι → ι → R}
    (hf : ∀ i, φ (f i) = ↑(fun y => (b.repr (F (b.equivFunL.symm y)) i : ℂ)))
    (hd : ∀ i j, φ (D i j) = ↑(fun y => jacobian b F (b.equivFunL.symm y) i j))
    (ht : ∀ N : ℕ, ∃ g : ι → ι → MvPowerSeries ι ℂ,
      (∀ i j, constantCoeff (g i j) = (B (b j) (b i) : ℂ)) ∧
      ∀ n ≤ N, ∀ ψ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n,
        IsLocalHom ψ → (∀ i, ψ (u (f i)) = 0) →
        ∀ i j, ψ ((∑ l, g i l * u (D l j)) - ∑ l, g j l * u (D l i)) = 0) :
    ∃ G, G 0 = B ∧ Relative G F := by
  obtain ⟨g,hg,he⟩ := approximate_pairing hu f D (fun i j => (B (b j) (b i) : ℂ)) ht
  choose v hv hv' hzero using hr
  let A (i j : ι) (x : E) := v (g i j) (b.equivFunL x)
  have w : BoundedImage (inBasis b φ) :=
    inBasis_bounded b fun r => ⟨v r,hv r,hv' r⟩
  refine w.relative_matrix (A := A) (f := f) (D := D) (g := g) b hF hz h₀ hp
    ?_ ?_ ?_ ?_ ?_ he
  · intro i
    exact inBasis_rep b (u := fun x => (b.repr (F x) i : ℂ)) (hf i)
  · intro i j
    exact inBasis_rep b (u := fun x => jacobian b F x i j) (hd i j)
  · exact fun i j => inBasis_eq b (hv (g i j))
  · exact fun i j => inBasis_smooth b (hv' (g i j))
  · intro i j
    simp only [A,map_zero,hzero,hg,Complex.ofReal_re]

end UniqueCFT.Rigidity.Arc
end
