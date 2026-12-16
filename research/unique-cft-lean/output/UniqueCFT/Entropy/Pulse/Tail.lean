module

public import UniqueCFT.Entropy.Pulse.Recovery

/-!
# Vanishing cost of the remote tail

One finite charge on a common large tail suffices. Each matrix test
inside that tail eventually commutes with the later tails. Read the
later tail first, then read the matrix test. The second increment
converges to its original value by finite-side purification.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X Y F : VonNeumannAlgebra H} {Z : ℕ → VonNeumannAlgebra H}

/-- The large test Y is exhausted by factors that eventually commute
with the sequence of remote tails. -/
structure TailTests (Y : VonNeumannAlgebra H) (Z : ℕ → VonNeumannAlgebra H) where
  seq : ℕ → VonNeumannAlgebra H
  matrices : Matrices atTop seq Y
  separate : ∀ i, ∀ᶠ n in atTop, Apart (seq i) (Z n)

theorem Vacuum.tail_test_le (v : Vacuum Ω) (hpq : P ≤ Q)
    (hy : Y ≤ P) (hx : X ≤ Y) (ha : Approximable X)
    (hf : Factor F) (hF : F ≤ Y) (hs : Apart F X) :
    chargeAt Ω Q.commutant P.commutant X +
      change Ω F (join Q.commutant X) (join P.commutant X) ≤
      chargeAt Ω Q.commutant P.commutant Y := by
  have he := v.recovery.split v.unit v.finite (adjoins Ω) (anti hpq)
    (anti (hx.trans hy)) (anti (hF.trans hy)) hs.symm ha hf.approximable
  refine le_trans (add_le_add le_rfl (change_le hf le_rfl _ _ _)) ?_
  rw [← he]
  exact chargeAt_mono _ _ _ (join_le.mpr ⟨hx,hF⟩)

variable [SeparableSpace H]

theorem Clears.eventually_apart_tests (h : Clears Y Z)
    (hanti : Antitone Z) (ha : ∀ n, Approximable (truncateRail Y (Z n))) : Nonempty (TailTests Y Z) := by
  obtain ⟨A,hA,hm⟩ := exists_matrices_of_limitHull ha (fun _ => truncateRail_le _ _) h
  exact ⟨⟨A, hm, fun i => (eventually_ge_atTop i).mono fun _ hn =>
      ((le_meet.mp (hA i)).2).trans (anti (hanti hn))⟩⟩

theorem Vacuum.tail_tendsto (v : Vacuum Ω) (hpq : P ≤ Q) (hy : Y ≤ P)
    (hz : ∀ n, Z n ≤ Y) (ha : ∀ n, Approximable (Z n))
    (hp : Clears P Z) (hq : Clears Q Z) (a : TailTests Y Z)
    (hf : chargeAt Ω Q.commutant P.commutant Y ≠ ⊤) :
    Tendsto (fun n => chargeAt Ω Q.commutant P.commutant (Z n)) atTop (𝓝 0) := by
  let E := chargeAt Ω Q.commutant P.commutant Y
  let T (n : ℕ) := chargeAt Ω Q.commutant P.commutant (Z n)
  have hl := Transfers.tendsto (v.recovery.single a.matrices) a.matrices (anti hpq) (anti hy)
  refine tendsto_order.mpr ⟨fun r hr => (not_lt_of_ge zero_le hr).elim, ?_⟩
  intro r hr
  by_contra hn
  have ht : ∃ᶠ n in atTop, r ≤ T n := (not_eventually.mp hn).mono fun _ => le_of_not_gt
  have h : r + E ≤ E := by
    apply le_of_tendsto (hl.const_add r)
    refine Eventually.of_forall fun i => ?_
    have hi := a.matrices.factor i
    have hsub := a.matrices.subset i
    have hsep := a.separate i
    have h₁ := hp.mutual_exterior v.unit hi (hsub.trans hy) hsep
    have h₂ := hq.mutual_exterior v.unit hi ((hsub.trans hy).trans hpq) hsep
    apply le_of_tendsto_of_frequently ((ENNReal.tendsto_ofReal (h₁.sub h₂)).const_add r)
    exact (ht.and_eventually hsep).mono fun n hn =>
      (add_le_add hn.1 le_rfl).trans (v.tail_test_le hpq hy (hz n) (ha n) hi hsub hn.2)
  exact hr.not_ge ((ENNReal.add_le_add_iff_right hf).mp (h.trans_eq (zero_add E).symm))

end UniqueCFT.Entropy.PulseWord.Algebra
end
