module

public import UniqueCFT.Entropy.Isolated.Centered
public import UniqueCFT.Entropy.Isolated.Move

/-! The single-color deletion bound in the coordinates of the
isolated-cost estimate. The marks need not be translates of each
other for this finite inequality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Sweep Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {x R L m d e g : ℝ} {F : ℕ → VonNeumannAlgebra H}

theorem marked_merges (v : Vacuum Ω) (hp : PlanarLocal M) (hs : CircleCover M R)
    (hu : PlanarRigid Ω M)
    (hc : ∀ U : Set ℂ, IsOpen U → U.Nonempty → Cyclic (M U) Ω)
    (hb : ContactBound Ω M R g) (hg : 0 ≤ g) (hL : 0 < L)
    (hm : 0 < m) (hd : m ≤ d) (he : e < R) (hR : 0 < R) (h : 2*R*e < m^2)
    (hf : ∀ j, Factor (F j))
    (hi : ∀ j : ℕ, F j ≤ M (atX (x+j*L) (slice L m d e))) :
    Merges Ω (fun n : ℕ => M (atX x (capWindow (2*R) (n*L))))
      (fun j : ℕ => M (atX (x+j*L) (capWindow (2*R) L))) F (L*g) := by
  have ht : PlanarMap Ω M M (fun z => z - (R:ℂ)*Complex.I) := by
    simpa only [rotation_apply,Circle.coe_one,one_mul] using hu 1 ((R:ℂ)*Complex.I)
  obtain ⟨u,hw,ht⟩ := ht
  have hu' (y b : ℝ) : conjugate u (M (tube R y (y+b))) = M (atX y (capWindow (2*R) b)) := by
    rw [← ht _ (isOpen_tube _ _ _) (window_tube _ _ _).bounded,preimage_tube]
  have hi' (j : ℕ) :
      conjugate u⁻¹ (F j) ≤ M (atX (x+j*L) (centered R L m d e)) := by
    have hz : (fun z => z - (R:ℂ)*Complex.I) ⁻¹' atX (x+j*L) (centered R L m d e) =
        atX (x+j*L) (slice L m d e) := by
      ext z
      rw [mem_preimage,centered_mem,sub_add_cancel]
    have hb' : Bornology.IsBounded (atX (x+j*L) (centered R L m d e)) :=
      (window_tube _ _ _).bounded.subset (centered_tube hm hd he)
    rw [conjugate_le,inv_inv,← ht _ (atX_open _ (centered_open _ _ _ _ _)) hb',hz]
    exact hi j
  have ht' := centered_merges v hp hs hu hc hb hg hL hm hd he hR h
    (fun j => (hf j).conjugate u⁻¹) hi'
  refine ht'.move v.unit u hw (fun n => hu' x (n*L)) (fun j => hu' _ _) ?_
  intro j
  rw [← conjugate_mul,mul_inv_cancel,conjugate_one]

theorem marked_delete (v : Vacuum Ω) (hp : PlanarLocal M) (hs : CircleCover M R)
    (hu : PlanarRigid Ω M)
    (hc : ∀ U : Set ℂ, IsOpen U → U.Nonempty → Cyclic (M U) Ω)
    (hb : ContactBound Ω M R g) (hg : 0 ≤ g) (hL : 0 < L)
    (hm : 0 < m) (hd : m ≤ d) (he : e < R) (hR : 0 < R) (h : 2*R*e < m^2)
    (hf : ∀ j, Factor (F j))
    (hi : ∀ j : ℕ, F j ≤ M (atX (x+j*L) (slice L m d e))) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      (mutualInfo Ω (F j) (M (atX (x+j*L) (capWindow (2*R) L))).commutant -
       mutualInfo Ω (F j) (history (M (atX x (capWindow (2*R) (n*L)))).commutant F j)))
      ≤ (n:ℝ) * (L*g) :=
  (marked_merges v hp hs hu hc hb hg hL hm hd he hR h hf hi).mono v n

end UniqueCFT.Entropy.Isolated
end
