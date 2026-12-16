module

public import UniqueCFT.Conformal.Pressure.Flat
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# A common density on a compact interval

The local estimates may use different reference backgrounds, flat
plates and shift lengths. Successive continuous cutoffs split each
perturbation into nonnegative pieces. The integrals of the pieces
add exactly, so only the largest local density is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : VonNeumannAlgebra H} {b g f w : Profile}
    {I J L : Set ℝ} {C D : ℝ}

/-- A common upper reference for a collection of signed changes. -/
structure PatchDensity (G : Ground H) (X : VonNeumannAlgebra H) (b : Profile)
    (I : Set ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ {w f}, Direction f → HasCompactSupport f → (∀ x, f x ≠ 0 → x ∈ I) →
    Direction (b-(w+f)) →
    stepCost G.vacuum (oppositeCut G.net) X w f ≤ ENNReal.ofReal (C * ∫ x, f x)

theorem LocalDensity.patch (d : LocalDensity G X g I C) (K : Kinematics G)
    (hΩ : ‖G.vacuum‖ = 1) (h : MixedCut G) (he : Direction (g-b)) :
    PatchDensity G X b I (max C 0) where
  nonneg := le_max_right _ _
  bound {w f} hf hc hi hd := by
    have h' : Direction (g-(w+f)) := by
      rw [show g-(w+f) = (g-b)+(b-(w+f)) by abel]
      exact he.add hd
    exact (d.bound K hΩ h hf hc hi h').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg (fun x => hf.nonneg x))))

namespace PatchDensity

theorem empty (G : Ground H) (X : VonNeumannAlgebra H) (b : Profile) :
    PatchDensity G X b ∅ 0 := by
  refine ⟨le_rfl,?_⟩
  intro w f _ _ hi _
  have hz : f = 0 := funext fun x => not_ne_iff.mp fun h => (hi x h).elim
  simp [stepCost,hz,chargeAt_self]

theorem shrink (d : PatchDensity G X b I C) (hs : J ⊆ I) : PatchDensity G X b J C :=
  ⟨d.nonneg,fun hf hc hi hd => d.bound hf hc (fun x hx => hs (hi x hx)) hd⟩

theorem enlarge (d : PatchDensity G X b I C) (he : C ≤ D) : PatchDensity G X b I D :=
  ⟨d.nonneg.trans he,fun hf hc hi hd => (d.bound hf hc hi hd).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he (integral_nonneg
      (fun x => hf.nonneg x))))⟩

private theorem scaled (hf : Direction f) (hg : Continuous g)
    (he : ∀ x, g x ∈ Icc (0:ℝ) 1) : Direction (g * f) := by
  obtain ⟨M,hM⟩ := hf.bounded
  refine ⟨fun x => mul_nonneg (he x).1 (hf.nonneg x), hg.mul hf.continuous, M, ?_⟩
  exact fun x => (mul_le_of_le_one_left (hf.nonneg x) (he x).2).trans (hM x)

theorem union (d : PatchDensity G X b I C) (e : PatchDensity G X b J D)
    (hΩ : ‖G.vacuum‖ = 1) (hb : Apart (oppositeCut G.net b) X)
    (hg : Continuous g) (hr : ∀ x, g x ∈ Icc (0:ℝ) 1) (hi : EqOn g 0 Iᶜ)
    (hl : EqOn g 1 L) : PatchDensity G X b (L ∪ J) (max C D) := by
  have du := d.enlarge (le_max_left C D)
  have eu := e.enlarge (le_max_right C D)
  refine ⟨du.nonneg,?_⟩
  intro w f hf hc hs hd
  let a := g * f
  let z := (1-g)*f
  have ha : Direction a := scaled hf hg hr
  have hz : Direction z := scaled hf (continuous_const.sub hg)
    (fun x => ⟨sub_nonneg.mpr (hr x).2, sub_le_self _ (hr x).1⟩)
  have hca : HasCompactSupport a := hc.mul_left
  have hcz : HasCompactSupport z := hc.mul_left
  have heq : a + z = f := by unfold a z; rw [← add_mul, add_sub_cancel, one_mul]
  have hi' (x : ℝ) (hx : a x ≠ 0) : x ∈ I := by
    by_contra hn
    have h₀ : g x = 0 := hi hn
    exact hx (by simp [a,h₀])
  have hj' (x : ℝ) (hx : z x ≠ 0) : x ∈ J := by
    have h₀ : f x ≠ 0 := fun h => hx (by simp [z,h])
    refine (hs x h₀).resolve_left fun hn => ?_
    have h₁ : g x = 1 := hl hn
    exact hx (by simp [z,h₁])
  rw [← heq, ← add_assoc] at hd
  have h₁ : Direction (b - (w+a)) := by
    simpa only [sub_add_eq_sub_sub,sub_add_cancel] using hd.add hz
  have hu := du.bound ha hca hi' h₁
  have hv := eu.bound hz hcz hj' hd
  have ht := oppositeCut_mono G.net
  rw [← heq, stepCost, ← add_assoc]
  refine (chargeAt_subadditive hΩ (hb.mono (ht (sub_nonneg.mp hd.nonneg)) le_rfl)
    (ht (le_add_of_nonneg_right ha.nonneg)) (ht (le_add_of_nonneg_right hz.nonneg))).trans
    ((add_le_add hu hv).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg du.nonneg (integral_nonneg fun x => ha.nonneg x))
    (mul_nonneg eu.nonneg (integral_nonneg fun x => hz.nonneg x)), ← mul_add]
  simp only [Pi.add_apply, integral_add (ha.continuous.integrable_of_hasCompactSupport hca)
    (hz.continuous.integrable_of_hasCompactSupport hcz)]

/-- Use a compact cover, with an inner open patch for each cutoff. -/
theorem of_cover (hΩ : ‖G.vacuum‖ = 1) (hb : Apart (oppositeCut G.net b) X)
    (hc : IsCompact L)
    (h : ∀ x ∈ L, ∃ I : Set ℝ, IsOpen I ∧ x ∈ I ∧ ∃ C, PatchDensity G X b I C) :
    ∃ C, PatchDensity G X b L C := by
  classical
  have hex (x : L) : ∃ (V U : Set ℝ) (C : ℝ) (p : Profile), IsOpen V ∧ x.val ∈ V ∧
      PatchDensity G X b U C ∧ Continuous p ∧ (∀ y, p y ∈ Icc (0:ℝ) 1) ∧
      EqOn p 0 Uᶜ ∧ EqOn p 1 V := by
    obtain ⟨U,hu,hx,C,hd⟩ := h x x.property
    obtain ⟨T,ht,hc',hs⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hx)
    obtain ⟨p,h₀,h₁,hr⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hc'
      (disjoint_compl_left_iff_subset.mpr hs)
    exact ⟨interior T,U,C,p,isOpen_interior,mem_interior_iff_mem_nhds.mpr ht,hd,
      p.continuous,hr,h₀,h₁.mono interior_subset⟩
  choose V U M p ho hi hd hp hr hz he using hex
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover V ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hi _⟩)
  suffices hh : ∃ C, PatchDensity G X b (⋃ i ∈ t, V i) C by
    obtain ⟨C,hC⟩ := hh
    exact ⟨C,hC.shrink ht⟩
  clear ht
  induction t using Finset.induction_on with
  | empty => simpa using (show ∃ C, PatchDensity G X b ∅ C from ⟨0,empty G X b⟩)
  | @insert i t _ ih =>
    obtain ⟨C,hC⟩ := ih
    rw [Finset.set_biUnion_insert]
    exact ⟨_,(hd i).union hC hΩ hb (hp i) (hr i) (hz i) (he i)⟩

end PatchDensity
end UniqueCFT.Entropy.Pressure
end
