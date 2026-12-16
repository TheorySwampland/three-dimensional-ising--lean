module

public import UniqueCFT.Lattice.PlaneMixedLimit
public import UniqueCFT.Entropy.Contact.Gain

/-! The geometric separation bound controls the finite information
along the tail. Fatou's lemma then gives a finite continuum integral
and a lower bound from the interior tests alone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Entropy.Mutual Entropy.Kosaki MeasureTheory Filter Set
open PulseWord.Algebra QFTModel.Ising3D
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H} {ν : CriticalState}
    {A L B R : ℕ → Finset PlaneSite}
    {a : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {M D : ℝ}

theorem lower (hΩ : ‖Ω‖ = 1)
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n))
    (hi : InnerComparison (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n))
      (resolvent Ω P Q))
    (hD : 0 < D) (ha' : Tendsto a atTop (𝓝 0)) (ha₀ : ∀ᶠ n in atTop, 0 < a n)
    (hsep : ∀ᶠ n in atTop, PlaneSeparated M D (a n) (ω n) (A n ∪ L n) (B n ∪ R n)) :
    FiniteInfo Ω P Q ∧ ∀ x < mutualInfo Ω P Q, ∀ᶠ n in atTop,
      x < mixedInfo (planeLaw ν) (A n) (L n) (B n) (R n) := by
  let ρ n := mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)
  have hp n : (ρ n).PosSemidef := mixedJoint_posSemidef (planeLaw ν) (ha n) (hb n) (hd n)
  have ht n : (ρ n).trace = 1 := trace_mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)
  obtain ⟨η,C,hη,_,hc⟩ := exists_planeSeparatedBound ν M hD
  have hu : ∀ᶠ n in atTop, info (ρ n) ≤ Real.log C := by
    filter_upwards [hsep,ha₀,ha'.eventually_le_const hη] with n hs hn he
    exact (hc.mixed hn he hs (ha n) (hb n) (hd n)).info_le (hp n) (ht n)
  have hf : FiniteInfo Ω P Q := by
    refine (product_tests hp ht).integrableOn_limit (C := Real.log C)
      ((integrand_continuous hΩ P Q).aestronglyMeasurable measurableSet_Ioi)
      (fun _ h => resolvent_lower hΩ P Q h) (hi.le_liminf hp ht) ?_
    filter_upwards [hu] with n hn
    rw [info_eq_relativeEntropy (hp n) (ht n)] at hn
    exact hn
  have hl : mutualInfo Ω P Q ≤ liminf (fun n => info (ρ n)) atTop :=
    (product_tests hp ht).inner_bound hf (hi.le_liminf hp ht)
      (fun n => (info_eq_relativeEntropy (hp n) (ht n)).ge) (isBoundedUnder_of_eventually_le hu)
  refine ⟨hf,fun x hx => ?_⟩
  have hh := eventually_lt_of_lt_liminf (hx.trans_le hl)
    (isBoundedUnder_of_eventually_ge (.of_forall fun n => info_nonneg (hp n) (ht n)))
  simpa only [ρ,info_mixedJoint] using hh

end UniqueCFT.StripWindow.Mixed
end
