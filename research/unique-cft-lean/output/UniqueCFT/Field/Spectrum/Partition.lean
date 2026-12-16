module

public import UniqueCFT.Field.Spectrum.Ordered

/-! Every compactly supported positive-time joint test can be removed
piece by piece with real product cutoffs. Each cutoff equals one on an
open patch of the support. Subtracting a cutoff piece strictly reduces
the finite cover needed by the remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction Filter Set Metric
open QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

variable {n : ℕ}

private theorem cutoff_at {p : Point 2} {A : Set (Point 2)} (hA : A ∈ 𝓝 p) :
    ∃ f : RealTest, HasCompactSupport (⇑f) ∧ tsupport (⇑f) ⊆ A ∧
      ∀ᶠ q in 𝓝 p, f q = 1 := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hA
  obtain ⟨χ,hχ,hχs,hχc⟩ :=
    exists_schwartz_cutoff_eq_one_on_compact_subset_open_with_compactSupport_fin
      (isCompact_closedBall p (r/2)) isOpen_ball (closedBall_subset_ball (half_lt_self hr))
  let f := SchwartzMap.postcompCLM Complex.reCLM χ
  have hs : tsupport (⇑f) ⊆ tsupport (⇑χ) := by
    refine closure_mono fun q hq hz => hq ?_
    change (χ q).re = 0
    rw [hz, Complex.zero_re]
  refine ⟨f,hχc.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (hχs.trans (ball_subset_closedBall.trans hsub)),?_⟩
  filter_upwards [closedBall_mem_nhds p (half_pos hr)] with q hq
  change (χ q).re = 1
  rw [hχ q hq, Complex.one_re]

private def cell (x : Config 2 n) (i : Fin n) : Set (Point 2) :=
  {p | 0 < p 0 ∧ (∀ j, i < j → p 0 < (x i 0 + x j 0) / 2) ∧
    (∀ j, j < i → (x j 0 + x i 0) / 2 < p 0)}

private theorem cell_nhds {x : Config 2 n} (hx : x ∈ OrderedPositiveTimeRegion 2 n) (i : Fin n) :
    cell x i ∈ 𝓝 (x i) := by
  have hc : ContinuousAt (fun p : Point 2 => p 0) (x i) := (continuous_apply _).continuousAt
  refine (hc.eventually (lt_mem_nhds (hx i).1)).and
    ((eventually_all.mpr (fun j => ?_)).and (eventually_all.mpr (fun j => ?_)))
  · by_cases hij : i < j
    · filter_upwards [hc.eventually (gt_mem_nhds (show x i 0 < (x i 0 + x j 0)/2 by
        linarith [(hx i).2 j hij]))] with p hp
      exact fun _ => hp
    · exact Eventually.of_forall (fun _ h => (hij h).elim)
  · by_cases hji : j < i
    · filter_upwards [hc.eventually (lt_mem_nhds (show (x j 0 + x i 0)/2 < x i 0 by
        linarith [(hx j).2 i hji]))] with p hp
      exact fun _ => hp
    · exact Eventually.of_forall (fun _ h => (hji h).elim)

def patch (u : OrderedTest n) := {x | ∀ᶠ y in 𝓝 x, product u y = 1}

theorem patch_cover : OrderedPositiveTimeRegion 2 n ⊆ ⋃ u : OrderedTest n, patch u := by
  intro x hx
  choose f hf hs he using fun i => cutoff_at (cell_nhds hx i)
  let u : OrderedTest n :=
    ⟨f,hf, fun i _ hp => (hs i hp).1, fun i j hij _ hp _ hq =>
      ((hs i hp).2.1 j hij).trans ((hs j hq).2.2 i hij)⟩
  refine mem_iUnion.mpr ⟨u,?_⟩
  change ∀ᶠ y in 𝓝 x, product u y = 1
  have ht : ∀ᶠ y in 𝓝 x, ∀ i, f i (y i) = 1 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (he i)
  filter_upwards [ht] with y hy
  rw [product_apply, Finset.prod_eq_one (fun i _ => hy i), Complex.ofReal_one]

theorem compact_source_induction (f : Source 2 n)
    {P : euclideanPositiveTimeSubmodule (d := 2) n → Prop}
    (hp : ∀ (u : OrderedTest n) (g : Test 2 n), P (cutMap u g))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) :
    P ⟨f.f,f.ordered⟩ := by
  classical
  obtain ⟨s,hs⟩ := f.compact.isCompact.elim_finite_subcover patch
    (fun _ => isOpen_setOfPred_eventually_nhds) (f.ordered.trans patch_cover)
  suffices ∀ g : euclideanPositiveTimeSubmodule (d := 2) n,
      tsupport (⇑g.val) ⊆ ⋃ u ∈ s, patch u → P g from this _ hs
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    have h : g = 0 := by
      apply Subtype.ext
      apply SchwartzMap.ext
      intro x
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have hh := hg hx
      simp at hh
    rwa [h]
  | @insert u s _ ih =>
    intro g hg
    let a := cutMap u g.val
    let b := g - a
    have hb : P b := by
      apply ih
      intro x hx
      have h₁ : x ∈ tsupport (⇑g.val) := by
        by_contra h
        refine absurd hx ?_
        rw [notMem_tsupport_iff_eventuallyEq] at h ⊢
        filter_upwards [h] with y hy
        change g.val y - (cutMap u g.val).val y = 0
        rw [cut_apply, show g.val y = 0 from hy, mul_zero, sub_self]
      have h₂ : x ∉ patch u := by
        intro h
        refine absurd hx ?_
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [h] with y hy
        change g.val y - (cutMap u g.val).val y = 0
        rw [cut_apply, hy, one_mul, sub_self]
      have hv := hg h₁
      rw [Finset.set_biUnion_insert] at hv
      exact hv.resolve_left h₂
    have he : g = a + b := (add_sub_cancel a g).symm
    rw [he]
    exact add _ _ (hp u g.val) hb

end UniqueCFT.GNS.Spectrum.Wick
end
