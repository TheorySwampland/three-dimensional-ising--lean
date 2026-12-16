module

public import UniqueCFT.Entropy.Pulse.Recovery

/-!
# Moving the exterior of a fixed opening

For increasing inner windows, approximate every finite observation on
the limiting test. For a decreasing family of exterior commutants, a
fixed opening on the inner side allows relative recovery and finite
purification. The full testing sequence need not be monotone.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q F E U X : VonNeumannAlgebra H}
    {Z S : ℕ → VonNeumannAlgebra H}

theorem limitHull.mono (h : ∀ n, S n ≤ Z n) : limitHull S ≤ limitHull Z := by
  intro a ha
  apply mem_limitHull.mpr
  intro b hb
  apply mem_limitHull.mp ha
  intro c hc
  obtain ⟨d,K,hd,hk,ht⟩ := (show Approx S c from hc)
  exact hb c ⟨d,K,fun n => h n (hd n),hk,ht⟩

theorem limitHull.adjoin (h : U ≤ limitHull S) (E : VonNeumannAlgebra H) :
    join U E ≤ limitHull (fun n => join (S n) E) :=
  join_le.mpr ⟨h.trans (limitHull.mono (fun _ => le_join_left _ _)),
    limitHull.eventual (Eventually.of_forall fun _ => le_join_right _ _)⟩

variable [SeparableSpace H]

theorem limitHull.charge (h : X ≤ limitHull Z) (hr : Recovery Ω)
    (hz : ∀ n, Z n ≤ X) (hw : ∀ n, Approximable (Z n)) (hpq : P ≤ Q) (ha : Apart Q X) :
    Tendsto (fun n => chargeAt Ω P Q (Z n)) atTop (𝓝 (chargeAt Ω P Q X)) := by
  obtain ⟨A,ha',hm⟩ := exists_matrices_of_limitHull hw hz h
  have ht := Transfers.tendsto (hr.single hm) hm hpq ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => change_le (hm.factor n) (ha' n) _ _ _)
    (fun n => chargeAt_mono _ _ _ (hz n))

theorem limitHull.mutual_commutant (h : U ≤ limitHull S) (hΩ : ‖Ω‖ = 1)
    (hs : ∀ n, S n ≤ U) (hf : Factor F) (ha : F ≤ U)
    (he : ∀ᶠ n in atTop, F ≤ S n) :
    Tendsto (fun n => mutualInfo Ω F (S n).commutant) atTop
      (𝓝 (mutualInfo Ω F U.commutant)) := by
  have hi := limitHull.relative h hs hf he Ω
  have hl := hi.mutual_tendsto hΩ hf
    (show Apart F (truncateRail U F) from Apart.symm (le_meet.mp le_rfl).2)
  have eq (A : VonNeumannAlgebra H) (hx : F ≤ A) :
      mutualInfo Ω F A.commutant = 2 * factorEntropy Ω F - mutualInfo Ω F (truncateRail A F) := by
    have hp := hf.purification hΩ (anti hx)
    rw [cap, commutant_join, VonNeumannAlgebra.commutant_commutant] at hp
    exact eq_sub_of_add_eq hp
  rw [eq U ha]
  exact (hl.const_sub _).congr' (he.mono fun n hn => (eq _ hn).symm)

theorem limitHull.mutual_cap (h : U ≤ limitHull S) (hΩ : ‖Ω‖ = 1)
    (hs : ∀ n, S n ≤ U) (hf : Factor F) (he : F ≤ E) :
    Tendsto (fun n => mutualInfo Ω F (cap (S n) E)) atTop (𝓝 (mutualInfo Ω F (cap U E))) :=
  limitHull.mutual_commutant (limitHull.adjoin h E) hΩ
    (fun n => join_mono (hs n) le_rfl) hf (he.trans (le_join_right _ _))
    (Eventually.of_forall fun _ => he.trans (le_join_right _ _))

end UniqueCFT.Entropy.PulseWord.Algebra
end
