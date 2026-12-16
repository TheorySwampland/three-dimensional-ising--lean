module

public import UniqueCFT.Lattice.Report.Arc.MarkedExchange
public import UniqueCFT.Lattice.Report.Arc.Contact.Local
public import UniqueCFT.Lattice.Report.Arc.WordProject

/-! Local marked differentiation. The projected posterior satisfies the
word law from its centered cell. Its marked exchange and the derivative
of the moving invisible summand both tend to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Filter TensorProduct
open scoped Topology TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading b n Y} {D : Differential A B} {V : Local B Y}
    {H : Type} [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}
    {M : Mark A H →ₗ[A] Local A Y} {C : Module.End A (Mark A H)}
    {ℓ : Local B Y →ₗ[B] B} {φ ψ : Y → Y}

theorem lower_invisible (D : Differential A B) (c : Base B)
    (K : Mark A H →ₗ[A] Local A Y) (hK : ∀ x, K x ∈ Resampling.extended b w a q)
    (x : Mark B H) :
    D.lowerMap K x ∈ Resampling.extended c w a (D.project.toLinearMap.rTensor _ q) := by
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    rw [D.lowerMap_tmul]
    exact Submodule.smul_mem _ u (Contact.project_extended c D (hK _))
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

set_option maxHeartbeats 1200000 in
theorem marked_commutator (hn : 2 ≤ n) (h : Solved w a q T)
    (c : Base B) (hr : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hw : WordLaw w a q q T) (hV : Ratio w a V (D.dot.rTensor _ q))
    (hL : let _ := localTopology Y; ScalarRead L)
    (hm : ∀ x, L (D.lowerMap M x) = x)
    (hM : ∀ x, reverse w a q T (M x) - M (C x) ∈ Resampling.extended b w a q) :
    let r := D.project.toLinearMap.rTensor _ q
    let R := reverse w a r (T.project c D.project)
    let I := D.insertion c T R 0 (unit B Y)
    (∀ F ∈ Resampling.extended c w a r, L F = 0) →
    (∀ J, L (R J) = D.lowerMap C (L J)) →
    SymmetricRows R ℓ φ ψ → ScalarDensity ℓ φ ψ V → ScalarDensity ℓ φ ψ I →
    RapidZero a (transported n R V I - V) →
    (∀ x, SpatialBound n L (D.lowerMap M x) ℓ φ ψ) →
    ∀ (x : Mark B H) (l : Mark B H →ₗ[ℝ] ℝ),
      Tendsto (fun j => l ((D.lowerMap C * connection D L M V (taper hn (j+1) 0) -
        connection D L M V (taper hn j 0) * D.lowerMap C) x)) atTop (𝓝 (l (D.dotMap C x))) := by
  intro r R I hz hl hs hv hi hW hx x l
  let K := (reverse w a q T).comp M - M.comp C
  have hK : ∀ y, K y ∈ Resampling.extended b w a q := hM
  have hr₀ := regularEnergy_push hr D.project.toLinearMap
  have hword := hw.project h c D.project
  have hm' (y) : R (D.lowerMap M y) - D.lowerMap M (D.lowerMap C y) ∈
      Resampling.extended c w a r := by
    have h' := lower_invisible D c K hK y
    simp only [K,D.lower_sub,D.lower_comp,h.lower_reverse c D,LinearMap.comp_apply,
      LinearMap.sub_apply] at h'
    exact h'
  exact commutator D L M C (reverse w a q T) V (fun j => taper hn j 0) hm x l
    (Contact.connection_limit hn c hr₀ hV hL hz hK x l)
    (marked_exchange hn h c hr ho hV hL hword hz hl hm' hs hv hi hW hx x l)

end UniqueCFT.Report.Arc.Posterior
end
