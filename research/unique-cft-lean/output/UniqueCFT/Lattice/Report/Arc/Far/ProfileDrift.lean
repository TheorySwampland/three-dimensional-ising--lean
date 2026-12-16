module

public import UniqueCFT.Lattice.Report.Arc.Far.ProfileHigh
public import UniqueCFT.Lattice.Report.Arc.Far.Invisible

/-! Replacing the reverse image of each mark by its representative
in the deformed quotient. The number of marks and the scalar row
are fixed, and the decay order is arbitrary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Null.Resampling Rigidity.Profile
open Separation (profile)
open scoped Classical TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}
    {F G : ι → Local B Y}

omit [Nontrivial ι] in
theorem others_congr {i : ι} (h : ∀ j, j ≠ i → F j = G j)
    (z : Grid (ι × Fin 3)) : others F i z = others G i z := by
  refine eval_ext fun x => ?_
  rw [others,others,Separation.eval_bundle,Separation.eval_bundle]
  exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]

variable [Fintype Y] {b : Null.Base B} {w : Radial.Weight} {a : Y}
    {q : B ⊗[ℝ] Radial.Space Y}

theorem profile_update (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0) (hq : RegularEnergy w a q)
    {i : ι} (he : ∀ j, j ≠ i → F j = G j) (hi : F i - G i ∈ extended b w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) :
    (profile ι).Bound (fun z => profileSample L l F z - profileSample L l G z) := by
  obtain ⟨p,Q,ht⟩ := (framed_others a F i).remainder (mark_short i)
    innerWidth_near hL hz hq l
  refine ⟨Q,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := ht N _ (finite_extended hi N p)
  refine ⟨C,hC,fun z => ?_⟩
  dsimp only
  rw [profile_erase L l F i,profile_erase L l G i,←others_congr he,←sample_sub]
  exact hc z

theorem profile_congr (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0) (hq : RegularEnergy w a q)
    (he : ∀ i, F i - G i ∈ extended b w a q) (l : Mark B H →ₗ[ℝ] ℝ) :
    (profile ι).Bound (fun z => profileSample L l F z - profileSample L l G z) := by
  let J := fun (t : Finset ι) i => if i ∈ t then F i else G i
  have ht (t : Finset ι) : (profile ι).Bound
      (fun z => profileSample L l (J t) z - profileSample L l G z) := by
    induction t using Finset.induction with
    | empty =>
      have hh : J ∅ = G := funext fun i => ite_eq_right (Finset.notMem_empty i)
      simp only [hh,sub_self]
      exact Separation.Scale.zero _
    | @insert i t hi ih =>
      have hh (j) (hj : j ≠ i) : J (insert i t) j = J t j := by simp only [J,Finset.mem_insert,hj,
        false_or]
      have hh' : J (insert i t) i - J t i ∈ extended b w a q := by
        simp only [J,ite_eq_left (Finset.mem_insert_self i t),ite_eq_right hi]
        exact he i
      exact ((profile_update hL hz hq hh hh' l).add ih).congr fun _ => sub_add_sub_cancel _ _ _
  have hh : J Finset.univ = F := funext fun i => ite_eq_left (Finset.mem_univ i)
  simpa only [hh] using ht Finset.univ

theorem profile_drift {n : ℕ} {T : Reading b n Y}
    (h : Posterior.Solved w a q T) (hc : RegularEnergy w a q) (ho : Odd n)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ X ∈ extended b w a q, L X = 0)
    (hF : ∀ i, Posterior.reverse w a q T (F i) - G i ∈ extended b w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) :
    let R := Posterior.reverse w a q T
    (profile ι).Bound (fun z =>
      l (L (R (bundle (fun i => shiftA B Y (placeGrid (n • z) i) (F i))))) -
        profileSample L l G z) := by
  have hu := scalar_rows hL l (Separation.many h hc ho F)
  have hv := profile_congr (F := fun i => Posterior.reverse w a q T (F i))
    (G := G) hL hz hc hF l
  intro R
  refine (hu.add hv).congr fun z => ?_
  simp only [profileSample,map_sub,sub_add_sub_cancel,R,
    show placeGrid (n • z) = fun i => n • placeGrid z i from rfl]

end UniqueCFT.Report.Arc.Far
end
