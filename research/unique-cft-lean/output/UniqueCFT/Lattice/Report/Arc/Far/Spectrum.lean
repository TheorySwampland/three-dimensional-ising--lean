module

public import UniqueCFT.Lattice.Report.Arc.Far.Expand
public import UniqueCFT.Lattice.Report.Arc.Far.Invisible
public import UniqueCFT.Lattice.Report.Arc.Far.Beyond
import Mathlib.Tactic.Abel

/-! Finite spectral truncation of an arbitrary right insertion.
A lower threshold removes the low modes exactly. If the threshold
itself contributes, that single mode is retained in the comparison. -/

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

/-- It suffices to remove finitely many real modes at each pair
of prescribed rate and seminorm orders. -/
structure Spectrum (b : Null.Base B) (w : Weight) (a : Y) (q : B ⊗[ℝ] Space Y)
    (U : ∀ e, Local B Y →ₗ[B] E e) (M : ∀ e, E e →ₗ[B] Local B Y) : Prop where
  section_eq : ∀ e x, U e (M e x) = x
  orthogonal : ∀ e f, e ≠ f → (U e).comp (M f) = 0
  finite : ∀ d p, ∃ D : Finset ℝ, ∀ V : Local B Y, (∀ e ∈ D, U e V = 0) →
    FiniteOrder d p (fun k => project b w a q k V)

theorem Spectrum.beyond (h : Spectrum b w a q U M)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    {J V : Local B Y} {r : ℝ} (l : Mark B H →ₗ[ℝ] ℝ)
    (hv : ∀ e ≤ r, U e V = 0)
    (hh : ∀ e > r, ∀ x, Beyond r (sample L l J (M e x))) :
    Beyond r (sample L l J V) := by
  obtain ⟨m,hm⟩ := exists_nat_gt r
  obtain ⟨d,p,ht⟩ := remainder hL hz hq l m
  obtain ⟨D,hd⟩ := h.finite d p
  let S := D.filter (r < ·)
  let W := ∑ e ∈ S, M e (U e V)
  have hu : ∀ e ∈ D, e ∉ S → U e V = 0 :=
    fun e he hs => hv e (le_of_not_gt fun h => hs (Finset.mem_filter.mpr ⟨he,h⟩))
  have hw : ∀ e ∈ D, U e (V-W) = 0 :=
    expand_remaining h.section_eq h.orthogonal V hu
  obtain ⟨C,hC,hb⟩ := ht J _ (hd _ hw)
  have h₀ : Beyond r (sample L l J (V-W)) := Beyond.natural hm hC hb
  have h₁ : Beyond r (sample L l J W) := by
    have he : sample L l J W = fun z => ∑ e ∈ S, sample L l J (M e (U e V)) z := by
      funext z
      simp only [sample,pairAt,W,map_sum]
    rw [he]
    exact Beyond.sum (f := fun e => sample L l J (M e (U e V)))
      fun e he => hh e (Finset.mem_filter.mp he).2 _
  have he : sample L l J V = fun z => sample L l J (V-W) z + sample L l J W z := by
    funext z
    rw [sample_sub,sub_add_cancel]
  rw [he]
  exact h₀.add h₁

theorem Spectrum.principal (h : Spectrum b w a q U M)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    {J V : Local B Y} {r : ℝ} (l : Mark B H →ₗ[ℝ] ℝ)
    (hv : ∀ e < r, U e V = 0)
    (hh : ∀ e > r, ∀ x, Beyond r (sample L l J (M e x)))
    {g : Site → ℝ}
    (he : Beyond r (fun z => sample L l J (M r (U r V)) z - g z)) :
    Beyond r (fun z => sample L l J V z - g z) := by
  have hu (e : ℝ) (ee : e ≤ r) : U e (V - M r (U r V)) = 0 := by
    rw [map_sub]
    rcases ee.eq_or_lt with rfl|ht
    · rw [h.section_eq,sub_self]
    rw [hv e ht,← LinearMap.comp_apply,h.orthogonal _ _ ht.ne,LinearMap.zero_apply,sub_zero]
  have ht := (h.beyond hL hz hq l hu hh).add he
  simpa only [sample_sub,sub_add_sub_cancel] using ht

end UniqueCFT.Report.Arc.Far
end
