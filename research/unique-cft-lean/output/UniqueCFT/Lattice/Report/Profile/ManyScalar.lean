module

public import UniqueCFT.Lattice.Report.Profile.Many
public import UniqueCFT.Analysis.Rigidity.Profile.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Scalar linearity of the limiting many-point kernel. Multiplication
by a coefficient moves out of a single slot at every lattice point,
through the inverse normalization and through the limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile Filter
open Function (update)
open scoped Classical Topology

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, Module B (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Module B Z]
    {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] Z} {J : ∀ i, V i →ₗ[ℝ] Local B Y}
    {A : ∀ i, V i ≃L[ℝ] V i} {F : Z ≃L[ℝ] Z}

def ScalarSlots (B : Type) [CommRing B] [∀ i, Module B (V i)] [Module B Z]
    (P : ContinuousMultilinearMap ℝ V Z) : Prop :=
  ∀ v i (c : B) y, P (update v i (c • y)) = c • P (update v i y)

omit [∀ i, FiniteDimensional ℝ (V i)] in
theorem manyInput_smul (hJ : ∀ i (c : B) v, J i (c • v) = c • J i v)
    (x : Grid (ι × Fin 3)) (v : ∀ i, V i) (i : ι) (c : B) (y : V i) :
    manyInput J x (update v i (c • y)) = c • manyInput J x (update v i y) := by
  refine eval_ext fun z => ?_
  let f := fun (t : ∀ i, V i) j => eval z (shiftA B Y (placeGrid x j) (J j (t j)))
  have he (t) : eval z (manyInput J x t) = ∏ j, f t j := Far.eval_bundle z _
  rw [he,map_smul,he,smul_eq_mul,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (f (update v i y)) (Finset.mem_univ i)]
  have hh : f (update v i (c • y)) i = c * f (update v i y) i := by
    simp only [f,Function.update_self,hJ,map_smul,smul_eq_mul]
  rw [hh,mul_assoc]
  refine congrArg (c * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_))
  simp only [f,Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem many_smul (L : Local B Y →ₗ[B] Mark B H)
    (hD : ∀ (c : B) v, D (c • v) = c • D v)
    (hJ : ∀ i (c : B) v, J i (c • v) = c • J i v) (x : Grid (ι × Fin 3)) :
    ScalarSlots B (many L D J x) := by
  intro v i c y
  change D (L (manyInput J x _)) = c • D (L (manyInput J x _))
  rw [manyInput_smul hJ,map_smul,hD]

omit [Fintype ι] [Algebra ℝ B] [FiniteDimensional ℝ B] [∀ i, FiniteDimensional ℝ (V i)] in
theorem ScalarSlots.iterate
    (hA : ∀ i (c : B) v, A i (c • v) = c • A i v)
    (hF : ∀ (c : B) v, F (c • v) = c • F v)
    {P : ContinuousMultilinearMap ℝ V Z} (hp : ScalarSlots B P) (k : ℕ) :
    ScalarSlots B (((manyCoupling A F).symm.toContinuousLinearMap ^ k) P) := by
  have hi (i) (c : B) (v : V i) : (A i).symm (c • v) = c • (A i).symm v := by
    apply (A i).injective
    rw [hA,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  induction k with
  | zero => rw [pow_zero,one_apply_eq_self]; exact hp
  | succ k ih =>
    intro v i c y
    have he (z : V i) : (fun j => (A j).symm (update v i z j)) =
        update (fun j => (A j).symm (v j)) i ((A i).symm z) := by
      funext j
      by_cases hj : j = i
      · subst j; rw [Function.update_self,Function.update_self]
      rw [Function.update_of_ne hj,Function.update_of_ne hj]
    rw [pow_succ',mul_apply_eq_comp,ContinuousLinearEquiv.coe_coe,manyCoupling_inv,
      manyCoupling_inv,he,he,hi,ih,hF]

variable [Nontrivial ι] [FiniteDimensional ℝ Z] [SMulCommClass ℝ B Z] {n : ℕ}

theorem many_scalar (hs : Scheme (V := ContinuousMultilinearMap ℝ V Z) n (separation ι)
    (manyCoupling A F) (fun z => many L D J z))
    (hA : ∀ i (c : B) v, A i (c • v) = c • A i v)
    (hF : ∀ (c : B) v, F (c • v) = c • F v)
    (hD : ∀ (c : B) v, D (c • v) = c • D v)
    (hJ : ∀ i (c : B) v, J i (c • v) = c • J i v)
    (x : Config ι) (hx : x ∈ (separation ι).region) :
    ScalarSlots B (Rigidity.Profile.kernel n (manyCoupling A F) (fun z => many L D J z) x) := by
  intro v i c y
  let T : Z →ₗ[ℝ] Z :=
    { toFun := fun z => c • z
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun r z => (smul_comm r c z).symm }
  have ht := hs.limit hx
  refine tendsto_nhds_unique (ht.eval_const (update v i (c • y)))
    (((T.toContinuousLinearMap.continuous.tendsto _).comp
      (ht.eval_const (update v i y))).congr fun k => ?_)
  exact ((many_smul L hD hJ (cell n k x)).iterate hA hF k v i c y).symm

end UniqueCFT.Report.Profile
end
