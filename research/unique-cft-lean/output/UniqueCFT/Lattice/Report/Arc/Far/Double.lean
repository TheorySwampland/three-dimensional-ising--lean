module

public import UniqueCFT.Lattice.Report.Arc.Far.Spectrum
public import UniqueCFT.Lattice.Report.Arc.Far.LatticeSum
import Mathlib.Tactic.Abel

/-! Truncating the two legs in turn. The projections used on the
second leg need not agree with those used on the first leg, nor
do the two decay estimates need a common margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Radial Resampling
open scoped TensorProduct Classical

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {L : Local B Y →ₗ[B] Mark B H}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module B (E e)]
    {U : ∀ e, Local B Y →ₗ[B] E e} {M : ∀ e, E e →ₗ[B] Local B Y}
    {J V : Local B Y} {r s t : ℝ}

theorem Spectrum.beyond_left (h : Spectrum b w a q U M)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) (hv : ∀ e ≤ s, U e J = 0)
    (hh : ∀ e > s, ∀ x, Beyond r (sample L l (M e x) V)) :
    Beyond r (sample L l J V) := by
  obtain ⟨m,hm⟩ := exists_nat_gt r
  obtain ⟨d,p,ht⟩ := remainder_left hL hz hq l m
  obtain ⟨D,hd⟩ := h.finite d p
  let S := D.filter (s < ·)
  let W := ∑ e ∈ S, M e (U e J)
  have hu : ∀ e ∈ D, e ∉ S → U e J = 0 :=
    fun e he hs => hv e (le_of_not_gt fun h => hs (Finset.mem_filter.mpr ⟨he,h⟩))
  have hw : ∀ e ∈ D, U e (J-W) = 0 :=
    expand_remaining h.section_eq h.orthogonal J hu
  obtain ⟨C,hC,hb⟩ := ht V _ (hd _ hw)
  have h₀ : Beyond r (sample L l (J-W) V) := Beyond.natural hm hC hb
  have h₁ : Beyond r (sample L l W V) := by
    have he : sample L l W V = fun z => ∑ e ∈ S, sample L l (M e (U e J)) V z := by
      funext z
      simp only [sample,pairAt,W,map_sum,LinearMap.sum_apply]
    rw [he]
    exact Beyond.sum (f := fun e => sample L l (M e (U e J)) V)
      fun e he => hh e (Finset.mem_filter.mp he).2 _
  have he : sample L l J V = fun z => sample L l (J-W) V z + sample L l W V z := by
    funext z
    simp only [sample,pairAt,map_sub,LinearMap.sub_apply,sub_add_cancel]
  rw [he]
  exact h₀.add h₁

theorem Spectrum.double (h : Spectrum b w a q U M)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) (hj : ∀ e ≤ s, U e J = 0) (hv : ∀ e < t, U e V = 0)
    (hh : ∀ e > s, ∀ d ≥ t, ∀ x y, Beyond r (sample L l (M e x) (M d y))) :
    Beyond r (sample L l J V) := by
  obtain ⟨m,hm⟩ := exists_nat_gt r
  obtain ⟨d,p,ht⟩ := remainder hL hz hq l m
  obtain ⟨D,hd⟩ := h.finite d p
  let S := D.filter (t ≤ ·)
  let W := ∑ e ∈ S, M e (U e V)
  have hw : ∀ e ∈ D, U e (V-W) = 0 :=
    expand_filter h.section_eq h.orthogonal V (fun e _ => hv e)
  obtain ⟨C,hC,hb⟩ := ht J _ (hd _ hw)
  have h₀ : Beyond r (sample L l J (V-W)) := Beyond.natural hm hC hb
  have h₁ : Beyond r (sample L l J W) := by
    have he : sample L l J W = fun z => ∑ e ∈ S, sample L l J (M e (U e V)) z := by
      funext z
      simp only [sample,pairAt,W,map_sum]
    rw [he]
    refine Beyond.sum (f := fun e => sample L l J (M e (U e V))) (fun e he =>
      h.beyond_left hL hz hq l hj ?_)
    exact fun d hd x => hh d hd e (Finset.mem_filter.mp he).2 x _
  have he : sample L l J V = fun z => sample L l J (V-W) z + sample L l J W z := by
    funext z
    rw [sample_sub,sub_add_cancel]
  rw [he]
  exact h₀.add h₁

end UniqueCFT.Report.Arc.Far
end
