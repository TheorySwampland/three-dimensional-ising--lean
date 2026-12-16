module

public import UniqueCFT.Lattice.Report.Arc.Far.ProfileSample

/-! Taking a pure grid difference moves precisely one slot of
the joint reading. The other factors do not move, including for
high repeated differences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Rigidity.Profile
open scoped Classical TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B H Y : Type} [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H]

def others (J : ι → Local B Y) (i : ι) (z : Grid (ι × Fin 3)) :=
  Separation.bundle (Finset.univ.erase i) (fun j => shiftA B Y (placeGrid z j) (J j))

omit [Fintype ι] in
theorem mark_moved (z : Grid (ι × Fin 3)) (i : ι) (d : Fin 3) :
    placeGrid (z + step (i,d)) i = placeGrid z i + step d := by
  funext j
  simp [placeGrid,step]

omit [Fintype ι] in
theorem mark_fixed (z : Grid (ι × Fin 3)) {i j : ι} (hj : j ≠ i) (d : Fin 3) :
    placeGrid (z + step (i,d)) j = placeGrid z j := by
  funext r
  simp [placeGrid,step,hj]

variable [FiniteDimensional ℝ B] (L : Local B Y →ₗ[B] Mark B H)
    (l : Mark B H →ₗ[ℝ] ℝ) (J : ι → Local B Y)

theorem others_fixed (i : ι) (d : Fin 3) (z : Grid (ι × Fin 3)) :
    others J i (z + step (i,d)) = others J i z := by
  refine eval_ext fun x => ?_
  rw [others,others,Separation.eval_bundle,Separation.eval_bundle]
  exact Finset.prod_congr rfl fun j hj => by rw [mark_fixed z (Finset.mem_erase.mp hj).1]

theorem profile_erase (i : ι) (z : Grid (ι × Fin 3)) :
    profileSample L l J z = sample L l (others J i z) (J i) (placeGrid z i) := by
  let F := fun j => shiftA B Y (placeGrid z j) (J j)
  have he := Separation.bundle_insert (Finset.notMem_erase i Finset.univ) F
  rw [Finset.insert_erase (Finset.mem_univ i),Separation.bundle_univ,prod_comm] at he
  change l (L (bundle F)) = _
  rw [he]
  rfl

theorem profile_difference (i : ι) (d : Fin 3) (N : ℕ) (z : Grid (ι × Fin 3)) :
    diff (List.replicate N (i,d)) (profileSample L l J) z =
      sample L l (others J i z) (((shiftA B Y (step d) - 1)^N) (J i)) (placeGrid z i) := by
  induction N generalizing z with
  | zero => rw [List.replicate_zero,diff,pow_zero,one_apply_eq_self,profile_erase L l J i]
  | succ N ih =>
    rw [List.replicate_succ,diff_cons,ih,ih,others_fixed,mark_moved,pow_succ',mul_apply_eq_comp,
      LinearMap.sub_apply,one_apply_eq_self,sample_sub,sample_shift]

end UniqueCFT.Report.Arc.Far
end
