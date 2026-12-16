module

public import UniqueCFT.Entropy.WordVector
public import UniqueCFT.Entropy.WordMatrixUnit

/-!
# The diagonal representation on a finite direct sum

An operator commuting with the coordinate matrix units is diagonal.
Consequently the amplified image of a concrete von Neumann algebra is
itself a von Neumann algebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrixUnit (i j : ι) : Space ι H →L[ℂ] Space ι H :=
  (put i).comp (PiLp.proj 2 (fun _ => H) j)

omit [Fintype ι] in
theorem matrixUnit_apply (i j : ι) (x : Space ι H) : matrixUnit i j x = put i (x j) := rfl

theorem matrixUnit_commute (i j : ι) (a : H →L[ℂ] H) :
    matrixUnit i j * diag ι a = diag ι a * matrixUnit i j := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, matrixUnit_apply, matrixUnit_apply,
    diag_apply, diag_put]

theorem entry_diag (a : H →L[ℂ] H) (i : ι) : entry (diag ι a) i i = a := by
  apply ContinuousLinearMap.ext
  intro x
  change diag ι a (put i x) i = _
  rw [diag_apply, put_apply, ite_eq_left rfl]

theorem diag_injective (i : ι) :
    Function.Injective (diag ι : (H →L[ℂ] H) → Space ι H →L[ℂ] Space ι H) := by
  intro a b h
  calc
    a = entry (diag ι a) i i := (entry_diag _ _).symm
    _ = entry (diag ι b) i i := by rw [h]
    _ = b := entry_diag _ _

theorem diag_of_commuting (i : ι) {V : Space ι H →L[ℂ] Space ι H}
    (hc : ∀ j k, matrixUnit j k * V = V * matrixUnit j k) : diag ι (entry V i i) = V := by
  apply ContinuousLinearMap.ext
  intro x
  rw [decompose x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : matrixUnit j i (V (put i (x j))) = V (matrixUnit j i (put i (x j))) :=
    DFunLike.congr_fun (hc j i) (put i (x j))
  rw [matrixUnit_apply, matrixUnit_apply, put_apply, ite_eq_left rfl] at he
  rw [diag_put]
  exact he

theorem diag_mul (ι : Type*) [Fintype ι] (a b : H →L[ℂ] H) :
    diag ι (a*b) = diag ι a * diag ι b := rfl

variable [CompleteSpace H] [Nonempty ι] {A B : VonNeumannAlgebra H}

def lift (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : VonNeumannAlgebra H) :
    VonNeumannAlgebra (Space ι H) where
  toStarSubalgebra := diagonal ι A.toStarSubalgebra
  centralizer_centralizer' := by
    refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
    intro V hv
    let i := Classical.arbitrary ι
    have hd : diag ι (entry V i i) = V := by
      apply diag_of_commuting i
      intro j k
      apply hv
      rintro _ ⟨a, _, rfl⟩
      exact (matrixUnit_commute _ _ _).symm
    refine ⟨entry V i i, ?_, hd⟩
    change entry V i i ∈ A
    rw [← A.commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro b hb
    have he : diag ι b * V = V * diag ι b := by
      apply hv
      rintro _ ⟨a, ha, rfl⟩
      rw [← diag_mul, ← diag_mul, VonNeumannAlgebra.mem_commutant_iff.mp hb a ha]
    rw [← hd, ← diag_mul, ← diag_mul] at he
    exact diag_injective i he

theorem mem_lift {V : Space ι H →L[ℂ] Space ι H} :
    V ∈ lift ι A ↔ ∃ a ∈ A, diag ι a = V := Iff.rfl

theorem diag_mem (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {a : H →L[ℂ] H} (ha : a ∈ A) : diag ι a ∈ lift ι A :=
  ⟨a, ha, rfl⟩

theorem lift_mono (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h : A ≤ B) : lift ι A ≤ lift ι B := by
  rintro V ⟨a, ha, rfl⟩
  exact diag_mem _ (h ha)

theorem lift_apart (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h : Apart A B) : Apart (lift ι A) (lift ι B) := by
  rintro V ⟨a, ha, rfl⟩
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  rintro W ⟨b, hb, rfl⟩
  rw [← diag_mul, ← diag_mul, VonNeumannAlgebra.mem_commutant_iff.mp (h ha) _ hb]

def liftEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : VonNeumannAlgebra H) :
    A.toStarSubalgebra ≃⋆ₐ[ℂ] (lift ι A).toStarSubalgebra where
  toFun x := ⟨diag ι x.val, diag_mem (A := A) ι x.property⟩
  invFun y := ⟨(mem_lift (A := A) |>.mp y.property).choose,
    (mem_lift (A := A) |>.mp y.property).choose_spec.1⟩
  left_inv x := Subtype.ext (diag_injective (Classical.arbitrary ι)
    ((mem_lift (A := A)).mp (diag_mem (A := A) ι (a := x.val) x.property)).choose_spec.2)
  right_inv y := Subtype.ext ((mem_lift (A := A)).mp y.property).choose_spec.2
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' a := Subtype.ext (diag_star _ a.val)

theorem lift_factor (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ha : Factor A) :
    Factor (lift ι A) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := ha
  exact ⟨n, hn, ⟨e.trans (liftEquiv ι A)⟩⟩

end UniqueCFT.Entropy.PulseWord.Algebra.Amplification
end
