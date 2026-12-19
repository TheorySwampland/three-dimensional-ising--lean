module

public import StressTensor.IsingIII.DoubleCone.Delay.Threshold

/-! Finite, uniformly ordered delays for the real-time chart. No lower
bound on the separation of the insertion points is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open scoped Topology

variable {K : Set (Point 2)}

/-- One coefficient list works simultaneously at every point of the
compact set. The margin also applies to the first insertion. -/
structure Ordered {n : ℕ} (K : Set (Point 2)) (c : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < c i
  first : ∀ i, 4 < c i
  strict : StrictMono c
  gap : ∀ {i j}, i < j → 4 < c j - c i
  initial : ∀ i y, y ∈ K → c i • D y - (4 : ℝ) • (![1, 0, 0] : Point 2) ∈ openFutureCone 2
  ordered : ∀ {i j}, i < j → ∀ x ∈ K, ∀ y ∈ K,
    c j • D y - c i • D x - (4 : ℝ) • (![1, 0, 0] : Point 2) ∈ openFutureCone 2

private theorem choose_finite (P : ℝ → Prop) (Q : ℝ → ℝ → Prop)
    (hp : ∀ᶠ t in atTop, P t) (hq : ∀ s, ∀ᶠ t in atTop, Q s t) (n : ℕ) :
    ∃ c : Fin n → ℝ, (∀ i, P (c i)) ∧ ∀ i j, i < j → Q (c i) (c j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨c, hc, ho⟩ := ih
    have hq' : ∀ᶠ t in atTop, ∀ i, Q (c i) t := eventually_all.mpr (fun i => hq (c i))
    obtain ⟨a, ha, hd⟩ := (hp.and hq').exists
    refine ⟨Fin.snoc (α := fun _ => ℝ) c a, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases
      · simpa only [Fin.snoc_last] using ha
      · rename_i j
        simpa only [Fin.snoc_castSucc] using hc j
    · intro i j hij
      cases i using Fin.lastCases
      · exact (not_lt_of_ge (Fin.le_last j) hij).elim
      · rename_i i
        cases j using Fin.lastCases
        · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hd i
        · rename_i j
          simpa only [Fin.snoc_castSucc] using ho i j (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Any finite number of imaginary-time parameters can be placed in
strict order with a common margin on both sides of the chart. -/
theorem exists_ordered (hc : IsCompact K) (hk : K ⊆ cone) (n : ℕ) :
    ∃ c : Fin n → ℝ, Ordered K c := by
  let e : Point 2 := (4 : ℝ) • (![1, 0, 0] : Point 2)
  let P (t : ℝ) := 4 < t ∧ ∀ y ∈ K, t • D y - e ∈ openFutureCone 2
  let Q (s t : ℝ) := 4 < t - s ∧ ∀ x ∈ K, ∀ y ∈ K, t • D y - s • D x - e ∈ openFutureCone 2
  have hp : ∀ᶠ t in atTop, P t := by
    filter_upwards [eventually_gt_atTop (4 : ℝ), eventually_future hc hk (isCompact_singleton
      (x := e))] with t ht h
    exact ⟨ht, fun y hy => h y hy e (Set.mem_singleton e)⟩
  have hq (s : ℝ) : ∀ᶠ t in atTop, Q s t := by
    have hd : ContinuousOn D K := fun _ hx => (continuousAt_D (hk hx)).continuousWithinAt
    have hb : IsCompact ((fun x => s • D x + e) '' K) :=
      hc.image_of_continuousOn
        (((continuousOn_const (c := s)).smul hd).add (continuousOn_const (c := e)))
    filter_upwards [eventually_gt_atTop (4 + s), eventually_future hc hk hb] with t ht h
    refine ⟨lt_sub_iff_add_lt.mpr ht, fun x hx y hy => ?_⟩
    rw [sub_sub]
    exact h y hy _ ⟨x, hx, rfl⟩
  obtain ⟨c, hp', hq'⟩ := choose_finite P Q hp hq n
  have h₄ : (0 : ℝ) < 4 := by norm_num
  refine ⟨c, fun i => h₄.trans (hp' i).1, fun i => (hp' i).1, ?_, ?_, fun i => (hp' i).2, ?_⟩
  · intro i j hij
    exact sub_pos.mp (h₄.trans (hq' i j hij).1)
  · intro i j hij
    exact (hq' i j hij).1
  · intro i j hij
    exact (hq' i j hij).2

#check @Ordered.pos
#print axioms Ordered.pos
#check @Ordered.first
#print axioms Ordered.first
#check @Ordered.strict
#print axioms Ordered.strict
#check @Ordered.gap
#print axioms Ordered.gap
#check @Ordered.initial
#print axioms Ordered.initial
#check @Ordered.ordered
#print axioms Ordered.ordered
#check @exists_ordered
#print axioms exists_ordered

end StressTensor.IsingIII.DoubleCone.Delay
end
