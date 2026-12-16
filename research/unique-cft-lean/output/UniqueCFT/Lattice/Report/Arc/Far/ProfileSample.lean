module

public import UniqueCFT.Lattice.Report.Arc.Separation.Profile
public import UniqueCFT.Lattice.Report.Arc.Far.Exterior
public import UniqueCFT.Lattice.Report.Arc.EdgeDensity

/-! Scalar samples of a finite family of translated marks.
A single diameter polynomial suffices globally, even at collisions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Rigidity.Profile
open Separation (profile reach reach_bound reach_short)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι τ : Type*} {B H Y : Type} [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H]
    {L : Local B Y →ₗ[B] Mark B H} {s : Separation.Scale τ}
    {F : τ → Local B Y}

def profileSample [Fintype ι] (L : Local B Y →ₗ[B] Mark B H)
    (l : Mark B H →ₗ[ℝ] ℝ) (J : ι → Local B Y) (x : Grid (ι × Fin 3)) :=
  l (L (bundle (fun i => shiftA B Y (placeGrid x i) (J i))))

variable [FiniteDimensional ℝ B]

theorem scalar_rows (hL : let _ := localTopology Y; ScalarRead L)
    (l : Mark B H →ₗ[ℝ] ℝ) (h : s.Rows F) : s.Bound (fun z => l (L (F z))) := by
  obtain ⟨p,C,_,hc⟩ := read_control hL l
  refine (((total_rows p h).const_mul C).mul_const (total p (unit B Y))).le fun z => ?_
  have hu : prod B Y (F z) (unit B Y) = F z := eval_ext fun _ => by rw [eval_prod,eval_unit,mul_one]
  exact (show |l (L (F z))| = |l (L (prod B Y (F z) (unit B Y)))| by rw [hu]).trans_le
    (hc _ _)

theorem sample_low (hL : let _ := localTopology Y; ScalarRead L)
    (l : Mark B H →ₗ[ℝ] ℝ) (J V : Local B Y) :
    ∃ Q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Site, ‖sample L l J V z‖ ≤ K * extent z ^ Q := by
  have hJ := Separation.spatial.const_rows J
  have hV := (Separation.spatial.const_rows V).translate (v := id) Separation.spatial_short
  obtain ⟨Q,K,hK,hk⟩ := Separation.Scale.coarse_iff.mp (scalar_rows hL l (hJ.prod hV))
  refine ⟨Q,K,hK,fun z => ?_⟩
  rw [Real.norm_eq_abs,extent,real_norm]
  exact hk z

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem profile_rows (J : ι → Local B Y) :
    (profile ι).coarse.Rows (fun x => bundle (fun i => shiftA B Y (placeGrid x i) (J i))) := by
  have ht := Separation.marks_rows (z := placeGrid) Finset.univ J (reach_short (ι := ι))
    (fun i _ x => reach_bound x i)
  simpa only [Separation.marks,Separation.bundle_univ] using ht

theorem profile_low (hL : let _ := localTopology Y; ScalarRead L)
    (l : Mark B H →ₗ[ℝ] ℝ) (J : ι → Local B Y) :
    ∃ Q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖profileSample L l J z‖ ≤ K * extent z ^ Q := by
  obtain ⟨Q,K,hK,hk⟩ := Separation.Scale.coarse_iff.mp (scalar_rows hL l (profile_rows J))
  exact ⟨Q,K,hK,fun z => (Real.norm_eq_abs _).trans_le (hk z)⟩

end UniqueCFT.Report.Arc.Far
end
