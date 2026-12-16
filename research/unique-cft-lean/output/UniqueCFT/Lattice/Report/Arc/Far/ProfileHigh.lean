module

public import UniqueCFT.Lattice.Report.Arc.Far.ProfileDirection

/-! Pure differences of a separated array have arbitrarily rapid
spatial decay. The polynomial exponent in the diameter is fixed
before both the requested decay and the number of differences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Null.Resampling Rigidity.Profile
open Separation (profile reach_short reach_bound spread spread_near spread_bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {B H Y : Type} [CommRing B] [Algebra ℝ B] [AddCommGroup H] [Module ℝ H]

def innerWidth (z : Grid (ι × Fin 3)) := Separation.width 1 1 (spread z)

theorem innerWidth_near : Separation.near (profile ι) innerWidth :=
  spread_near.width 1 1

theorem mark_short (i : ι) :
    Separation.Short (profile ι) (fun z => latticeRadius (placeGrid z i)) :=
  reach_short.mono fun z => reach_bound z i

theorem framed_one (a : Y) {i j : ι} (hj : j ≠ i) (V : Local B Y) :
    Framed (profile ι) (fun z => placeGrid z i) innerWidth
      (fun z => shiftA B Y (placeGrid z j) V) := by
  have hs := (Separation.truncated_rows (profile ι) a innerWidth V).translate (mark_short j)
  refine ⟨_,Separation.shield_rows hs innerWidth,
    Separation.far_trim a innerWidth_near (mark_short j) V,?_⟩
  intro z
  have he := Separation.shield_outside (n := 1) (M := 1) (r := spread z)
    (Separation.truncate_reads a (innerWidth z) V) _ _ (spread_bound z hj)
  intro x y hxy
  apply he
  intro t ht
  exact hxy t fun hu => ht (included (show innerWidth z ≤
    Posterior.size 1 (1*(Separation.width 1 1 (spread z)+1)) by
      simp only [innerWidth,Posterior.size,one_mul]; omega) hu)

variable [FiniteDimensional ℝ B]

theorem framed_others (a : Y) (J : ι → Local B Y) (i : ι) :
    Framed (profile ι) (fun z => placeGrid z i) innerWidth (others J i) := by
  suffices ∀ t : Finset ι, i ∉ t → Framed (profile ι) (fun z => placeGrid z i) innerWidth
      (fun z => Separation.bundle t (fun j => shiftA B Y (placeGrid z j) (J j))) from
    this (Finset.univ.erase i) (Finset.notMem_erase _ _)
  intro t
  induction t using Finset.induction with
  | empty =>
    intro _
    simp only [Separation.bundle_empty]
    exact Framed.one
  | @insert j t hj ih =>
    intro hi
    have hne : j ≠ i := fun he => hi (he ▸ Finset.mem_insert_self _ _)
    simp only [Separation.bundle_insert hj]
    exact (framed_one a hne (J j)).prod (ih fun ht => hi (Finset.mem_insert_of_mem ht))

variable [Fintype Y] {b : Null.Base B} {w : Radial.Weight} {a : Y}
    {q : B ⊗[ℝ] Radial.Space Y} {L : Local B Y →ₗ[B] Mark B H}

theorem profile_high (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ V : Local B Y,
      FiniteOrder d p (fun k => project b w a q k (((shiftA B Y i - 1)^N) V)))
    (l : Mark B H →ₗ[ℝ] ℝ) (J : ι → Local B Y) :
    ∃ Q : ℕ, ∀ d : ℕ, ∀ i : ι × Fin 3, ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ z : Grid (ι × Fin 3), (1 + (separation ι).val (realPoint z)) ^ d *
        ‖diff (List.replicate N i) (profileSample L l J) z‖ ≤ K * extent z ^ Q := by
  choose p Q hQ using fun i => (framed_others a J i).remainder (mark_short i)
    innerWidth_near hL hz hq l
  refine ⟨∑ i, Q i,?_⟩
  rintro d ⟨i,r⟩
  obtain ⟨N,hN⟩ := hs d (p i) (step r)
  obtain ⟨C,hC,hc⟩ := hQ i d _ (hN (J i))
  refine ⟨N,C,hC,fun z => ?_⟩
  rw [profile_difference,Real.norm_eq_abs]
  have hp : Q i ≤ ∑ j, Q j :=
    Finset.single_le_sum (f := Q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (hc z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((profile ι).wide z) hp) hC)

end UniqueCFT.Report.Arc.Far
end
