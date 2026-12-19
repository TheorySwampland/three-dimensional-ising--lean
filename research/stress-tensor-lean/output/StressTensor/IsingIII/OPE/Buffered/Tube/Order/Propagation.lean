module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Patch
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Contact
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Permutation
import OSReconstruction.SCV.IdentityTheorem

/-! Analytic propagation across a multiple equal-time cluster.
For a single adjacent swap all other gaps may first be opened inside
the original neighborhood. Holomorphic uniqueness then gives agreement
on the entire new chamber of that same neighborhood. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open StressTensor.IsingIII.WardCharge.Observable.Local

variable {Λ : Type*} {J : JointField 2 H Λ} {W : JointDistribution 2 Λ}
    (hJ : J.IsLocal) (hw : J.Represents W) (hs : JointSpectralSupport W)

include hJ hw hs in
theorem adjacent (l : Fin (n+1) → Λ) {X : Config 2 (n+1)}
    (hx : Function.Injective X) (hp : ∀ j, 0 < X j 0)
    (hm : Monotone fun j => X j 0) (i : Fin n) (he : X i.castSucc 0 = X i.succ 0)
    {U : Set (Position (n+1))} (ho : IsOpen U) (hv : Convex ℝ U) (hu : wickRotate X ∈ U)
    {F : Position (n+1) → ℂ} (hF : DifferentiableOn ℂ F U)
    (h : Set.EqOn F (point (W (n+1) l)) (U ∩ forwardTube 2 (n+1))) :
    Set.EqOn F (branchValue W l (Equiv.swap i.castSucc i.succ))
      (U ∩ chamber (Equiv.swap i.castSucc i.succ)) := by
  let s := Equiv.swap i.castSucc i.succ
  let k := l ∘ (slot true i).succAbove
  let a := l (slot true i)
  have hk : (slot true i).insertNth a k = l := Fin.insertNth_self_removeNth _ _
  have h₁ : Separation.branch W k a i true = W (n+1) l := by
    rw [Separation.branch, hk]
  have h₂ : Separation.branch W k a i false = W (n+1) (l ∘ s) := by
    rw [Separation.branch, ← swap_insertNth, hk]
  obtain ⟨z,c,hz,hc,hi⟩ := exists_contact hp hx hm i he (ho.mem_nhds hu)
  obtain ⟨V,hV,⟨Z,hZ⟩,hVU,hv'⟩ := swap_patch hJ hw hs k a i hz hc ho hi hF
    (fun Y hY => by rw [h₁]; exact h hY)
  have hz' : Z ∈ U ∩ chamber s := ⟨hVU hZ,(hv' Z hZ).1⟩
  refine identity_theorem_product (ho.inter (chamber_open s))
    ⟨⟨Z,hz'⟩,(hv.inter (chamber_convex s)).isPreconnected⟩
    (hF.mono Set.inter_subset_left)
    ((branchValue_holomorphic W l s).mono Set.inter_subset_right) hz' ?_
  filter_upwards [hV.mem_nhds hZ] with Y hY
  have hy := (hv' Y hY).2
  rw [h₂] at hy
  exact hy

private theorem cancel_reorder (π : Equiv.Perm (Fin n)) (Z : Position n) :
    (Z ∘ π) ∘ π.symm = Z := by
  funext i
  simp

include hJ hw hs in
theorem swap_order (l : Fin (n+1) → Λ) {X : Config 2 (n+1)}
    (hx : Function.Injective X) (hp : ∀ j, 0 < X j 0)
    {π : Equiv.Perm (Fin (n+1))} (hπ : Compatible X π) (i : Fin n)
    (he : X (π i.castSucc) 0 = X (π i.succ) 0)
    {U : Set (Position (n+1))} (ho : IsOpen U) (hv : Convex ℝ U) (hu : wickRotate X ∈ U)
    {F : Position (n+1) → ℂ} (hF : DifferentiableOn ℂ F U)
    (h : Set.EqOn F (branchValue W l π) (U ∩ chamber π)) :
    Set.EqOn F (branchValue W l (π * Equiv.swap i.castSucc i.succ))
      (U ∩ chamber (π * Equiv.swap i.castSucc i.succ)) := by
  let V := (fun Z : Position (n+1) => Z ∘ π.symm) ⁻¹' U
  have hV : IsOpen V := ho.preimage (reorder_differentiable π.symm).continuous
  have hcv : Convex ℝ V := fun Z hZ Y hY _ _ ha hb hab =>
    hv (x := Z ∘ π.symm) (y := Y ∘ π.symm) hZ hY ha hb hab
  have hmem {Z : Position (n+1)} (hZ : Z ∈ U) : Z ∘ π ∈ V := by
    change (Z ∘ π) ∘ π.symm ∈ U
    rwa [cancel_reorder]
  let G := fun Z : Position (n+1) => F (Z ∘ π.symm)
  have hg : DifferentiableOn ℂ G V :=
    hF.comp (reorder_differentiable π.symm).differentiableOn (fun _ hZ => hZ)
  have heq : Set.EqOn G (point (W (n+1) (l ∘ π))) (V ∩ forwardTube 2 (n+1)) := by
    intro Z hZ
    have hc : (Z ∘ π.symm) ∘ π = Z := cancel_reorder π.symm Z
    have hZ' : Z ∘ π.symm ∈ U ∩ chamber π :=
      ⟨hZ.1,show (Z ∘ π.symm) ∘ π ∈ forwardTube 2 (n+1) by rw [hc]; exact hZ.2⟩
    exact (h hZ').trans (congrArg (point (W (n+1) (l ∘ π))) hc)
  have hd := adjacent hJ hw hs (l ∘ π) (hx.comp π.injective) (fun j => hp (π j))
    hπ i he hV hcv (hmem hu) hg heq
  intro Z hZ
  have hZ' : Z ∘ π ∈ V ∩ chamber (Equiv.swap i.castSucc i.succ) := ⟨hmem hZ.1,hZ.2⟩
  exact (congrArg F (cancel_reorder π Z)).symm.trans (hd hZ')

include hJ hw hs in
/-- One local branch suffices even if there are simultaneous ties in
several disjoint clusters. There is no loss of neighborhood under iteration. -/
theorem propagate (l : Fin n → Λ) {X : Config 2 n} (hx : Function.Injective X)
    (hp : ∀ i, 0 < X i 0) {π : Equiv.Perm (Fin n)} (hπ : Compatible X π)
    {U : Set (Position n)} (ho : IsOpen U) (hv : Convex ℝ U) (hu : wickRotate X ∈ U)
    {F : Position n → ℂ} (hF : DifferentiableOn ℂ F U)
    (h : Set.EqOn F (branchValue W l π) (U ∩ chamber π))
    (ρ : Equiv.Perm (Fin n)) (hρ : Compatible X ρ) :
    Set.EqOn F (branchValue W l ρ) (U ∩ chamber ρ) := by
  cases n with
  | zero => rwa [Subsingleton.elim ρ π]
  | succ n =>
    exact compatible_induction hπ hρ
      (fun σ => Set.EqOn F (branchValue W l σ) (U ∩ chamber σ)) h
      (fun _ hσ i he => swap_order hJ hw hs l hx hp hσ i he ho hv hu hF)

#check @adjacent
#print axioms adjacent
#check @swap_order
#print axioms swap_order
#check @propagate
#print axioms propagate

end StressTensor.IsingIII.OPE.Buffered.Tube
end
