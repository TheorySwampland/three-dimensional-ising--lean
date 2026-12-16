module

public import UniqueCFT.Lattice.Report.Profile.NearBundle
public import UniqueCFT.Lattice.Report.Profile.Many
public import UniqueCFT.Lattice.Report.Profile.Mark
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Slots

/-! Evaluation of the normalized observation and one retained
channel. The two matrix powers on the contracted slot cancel exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open Rigidity.Profile.Short (Nodes gapGrid back back_cancel fixed fixed_entry free free_entry
  binary binary_entry)

set_option synthInstance.maxSize 4096

variable {B H Y E : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : Option ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    {W : ι → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, CompleteSpace (W i)]
    {b : ℕ} {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] Z}
    {A : ∀ j, V j ≃L[ℝ] V j} {J : ∀ j, V j →ₗ[ℝ] Local B Y}

def travel (A : ∀ j, V j ≃L[ℝ] V j) (J : ∀ j, V j →ₗ[ℝ] Local B Y)
    (v : ∀ j, V j) (n : ℕ) (j : Option ι) := J j (back (A j) n (v j))

theorem near_primary
    (hK : Scheme (V := ContinuousMultilinearMap ℝ V Z) b (separation (Option ι)) (manyCoupling A (.refl ℝ Z))
      (fun z => many L D J z)) (v : ∀ j, V j) (i : ι) (n : ℕ) (z : Nodes ι) :
    (fixed hK v).entry n z = D (L (prod B Y (outside i z (travel A J v n))
      (shiftA B Y (placeGrid z (some i)) (center i z (travel A J v n))))) := by
  rw [fixed_entry, show (ContinuousLinearEquiv.refl ℝ Z).toContinuousLinearMap = 1 by rfl,
    one_pow,one_apply_eq_self,many_apply,near_bundle i]
  rfl

variable {X : ∀ j, W j ≃L[ℝ] W j} {P : ∀ j, W j →ₗ[ℝ] Local B Y}
    {U : Local B Y →ₗ[B] Mark B E} {M : Mark B E →ₗ[B] Local B Y}

theorem near_merge (i : ι) {π : Mark B E →ₗ[ℝ] W i}
    (hT : Scheme (V := ContinuousMultilinearMap ℝ W Z) b (separation ι) (manyCoupling X (.refl ℝ Z)) (fun z => many L D P z))
    (hG : Scheme (V := V (some i) →L[ℝ] V none →L[ℝ] W i) b
      (Rigidity.Profile.radial (Fin 3)) (coupling (A (some i)) (A none) (X i))
      (table U π (J (some i)) (J none)))
    (v : ∀ j, V j) (w : ∀ j, W j)
    (hm : ∀ x, P i (π x) = M x)
    (ha : ∀ j, j ≠ i → ∀ n, P j (back (X j) n (w j)) = travel A J v n (some j))
    (n : ℕ) (z : Nodes ι) :
    (free hT w i).entry n (dropGrid z)
        ((binary hG (v (some i)) (v none)).entry n (gapGrid i z)) =
      D (L (prod B Y (outside i z (travel A J v n))
        (shiftA B Y (placeGrid z (some i)) (M (U (center i z (travel A J v n))))))) := by
  rw [free_entry,binary_entry,back_cancel,
    show (ContinuousLinearEquiv.refl ℝ Z).toContinuousLinearMap = 1 by rfl,
    one_pow,one_apply_eq_self,many_apply]
  let f := fun j => P j ((Function.update (fun k => back (X k) n (w k)) i
    (table U π (J (some i)) (J none) (gapGrid i z)
      (back (A (some i)) n (v (some i))) (back (A none) n (v none)))) j)
  have hf (j : ι) (hj : j ≠ i) : f j = travel A J v n (some j) := by
    unfold f
    rw [Function.update_of_ne hj]
    exact ha j hj n
  have hi : f i = M (U (center i z (travel A J v n))) := by
    unfold f
    rw [Function.update_self,table_apply,hm]
    rfl
  exact congrArg (fun y => D (L y))
    ((near_channel i z (travel A J v n) f hf).trans (by rw [hi]))

end UniqueCFT.Report.Profile
end
