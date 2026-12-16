module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Lower

/-! The exterior variational estimate gives every strict upper bound
at a finite continuum integral. We impose the product estimate on
the tail where the physical separation applies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Entropy.Mutual Entropy.Kosaki MeasureTheory Filter Set
open PulseWord.Algebra QFTModel.Ising3D Matrix
open scoped Topology MatrixOrder Kronecker

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H} {ν : CriticalState}
    {A L B R : ℕ → Finset PlaneSite}
    {a : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {M D x : ℝ}

theorem upper_of_eventual
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {C : ℝ}
    (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1)
    (hb : ∀ᶠ n in atTop, ProductBound (ρ n) C)
    (ho : OuterComparison ρ (resolvent Ω P Q))
    (hf : FiniteInfo Ω P Q) (hx : mutualInfo Ω P Q < x) :
    ∀ᶠ n in atTop, info (ρ n) < x := by
  classical
  obtain ⟨m,hm⟩ := hb.exists
  have hC := hm.one_le (hr m)
  let σ (n : ℕ) := if ProductBound (ρ n) C then ρ n else product (ρ n)
  have he : ∀ᶠ n in atTop, σ n = ρ n := hb.mono fun _ h => ite_eq_left h
  have hs (n : ℕ) : (σ n).PosSemidef := by
    unfold σ
    split
    · exact hρ n
    exact product_posSemidef (hρ n)
  have ht (n : ℕ) : (σ n).trace = 1 := by
    unfold σ
    split
    · exact hr n
    exact trace_product (hr n)
  have hd (n : ℕ) : ProductBound (σ n) C := by
    unfold σ
    split
    · assumption
    refine ProductBound.mono (C := 1) ?_ hC
    exact ⟨traceRight (ρ n),traceLeft (ρ n),traceRight_posSemidef (hρ n),
      (trace_traceRight _).trans (hr n),traceLeft_posSemidef (hρ n),
      (trace_traceLeft _).trans (hr n),by rw [one_smul]; exact le_rfl⟩
  have ho' : OuterComparison σ (resolvent Ω P Q) := by
    intro t ht' X hX ε hε
    filter_upwards [he,ho t ht' X hX ε hε] with n hn h
    rwa [hn]
  let L := fun t : ℝ => 1 / (1 + t)
  have hl : IntegrableOn (integrand L) (Ioi 0) := by
    rw [show integrand L = 0 from funext fun _ => sub_self _]
    exact integrableOn_zero
  have hp := product_tests hs ht
  have hlo (t : ℝ) (ht' : 0 < t) :
      L t ≤ liminf (fun n => value (σ n) (product (σ n)) t) atTop := by
    have hu := isBoundedUnder_of_eventually_le (f := atTop)
      (Eventually.of_forall fun n => hp.upper n t ht')
    exact le_liminf_of_le hu.isCoboundedUnder_ge (.of_forall fun n => hp.lower n t ht')
  have hu : limsup (fun n => info (σ n)) atTop ≤ mutualInfo Ω P Q :=
    (entropy_sandwich hp (fun n => (info_eq_relativeEntropy (hs n) (ht n)).ge)
      hl hf hlo (ho'.regularize hs ht hd)).2.2
  have hu' := eventually_lt_of_limsup_lt (hu.trans_lt hx)
    (isBoundedUnder_of_eventually_le (.of_forall fun n => (hd n).info_le (hs n) (ht n)))
  filter_upwards [he,hu'] with n he' hn
  rwa [he'] at hn

theorem upper
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hd : ∀ n, Disjoint (A n ∪ L n) (B n ∪ R n))
    (ho : OuterComparison (fun n => mixedJoint (planeLaw ν) (ha n) (hb n) (hd n))
      (resolvent Ω P Q)) (hf : FiniteInfo Ω P Q)
    (hD : 0 < D) (ha' : Tendsto a atTop (𝓝 0)) (ha₀ : ∀ᶠ n in atTop, 0 < a n)
    (hsep : ∀ᶠ n in atTop, PlaneSeparated M D (a n) (ω n) (A n ∪ L n) (B n ∪ R n))
    (hx : mutualInfo Ω P Q < x) :
    ∀ᶠ n in atTop, mixedInfo (planeLaw ν) (A n) (L n) (B n) (R n) < x := by
  obtain ⟨η,C,hη,_,hc⟩ := exists_planeSeparatedBound ν M hD
  have hu : ∀ᶠ n in atTop,
      ProductBound (mixedJoint (planeLaw ν) (ha n) (hb n) (hd n)) C := by
    filter_upwards [hsep,ha₀,ha'.eventually_le_const hη] with n hs hn he
    exact hc.mixed hn he hs (ha n) (hb n) (hd n)
  have ht := upper_of_eventual (fun n => mixedJoint_posSemidef _ _ _ _)
    (fun n => trace_mixedJoint _ _ _ _) hu ho hf hx
  simpa only [info_mixedJoint] using ht

end UniqueCFT.StripWindow.Mixed
end
