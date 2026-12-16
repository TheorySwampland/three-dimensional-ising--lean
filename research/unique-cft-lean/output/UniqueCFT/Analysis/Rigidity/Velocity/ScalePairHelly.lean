module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleCandidates
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleHelly
public import Mathlib.Data.Fintype.Prod

/-! The shared center velocity works for all pairs of radii. For each
pair the two rates can depend on the radii, but their common one-sided
bound and their validity on both full closed balls are simultaneous. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {C ε R : ℝ} {x : E}

abbrev PairOuter (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Outer E × Bool
abbrev PairInner (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Outer (E × ℝ × ℝ)

theorem pair_scales_of_finite
    (hf : ∀ r : PairOuter E → ℝ, (∀ i, r i ∈ Ioc (0:ℝ) R) →
      ∀ y : PairOuter E → PairInner E → E, (∀ i j, y i j ∈ closedBall x (r i)) →
      ∃ u : E, ∃ k : PairOuter E → ℝ,
        (∀ i, Center F C x (u,k i) ∧ ∀ j, Fitted F C ε (r i) x (y i j) (u,k i)) ∧
        ∀ i j, k i ≤ k j + ε + ε*max (Real.log (r j)-Real.log (r i)) 0) :
    ∃ u : E, ∀ r ∈ Ioc (0:ℝ) R, ∀ s ∈ Ioc (0:ℝ) R,
      ∃ k ∈ candidates F C ε r x u, ∃ l ∈ candidates F C ε s x u,
        k ≤ l + ε + ε*max (Real.log s-Real.log r) 0 := by
  let I := ↥(Ioc (0:ℝ) R) × ↥(Ioc (0:ℝ) R)
  let J (p : I) := ↥(closedBall x p.1.val) × ↥(closedBall x p.2.val)
  let K (p : I) (q : J p) := scalePair F C ε p.1.val p.2.val x q.1.val q.2.val
  have hc (p : I) (q : J p) : Convex ℝ (K p q) := scalePair_convex _ _ _ _ _ _ _ _
  have hk (p : I) (q : J p) : IsCompact (K p q) := scalePair_compact _ _ _ _ _ _ _ _
  have he (p : Outer E → I) (q : ∀ a, PairInner E → J (p a)) :
      ∃ u : E, ∀ a, ∃ b : ℝ × ℝ, ∀ j, (u,b) ∈ K (p a) (q a j) := by
    let r : PairOuter E → ℝ := fun i => if i.2 then (p i.1).2.val else (p i.1).1.val
    let y : PairOuter E → PairInner E → E := fun i j =>
      if i.2 then (q i.1 j).2.val else (q i.1 j).1.val
    have hr : ∀ i, r i ∈ Ioc (0:ℝ) R := by
      rintro ⟨a,_|_⟩
      · exact (p a).1.property
      exact (p a).2.property
    have hy : ∀ i j, y i j ∈ closedBall x (r i) := by
      rintro ⟨a,_|_⟩ j
      · exact (q a j).1.property
      exact (q a j).2.property
    obtain ⟨u,k,hg,hl⟩ := hf r hr y hy
    refine ⟨u,fun a => ⟨(k (a,false),k (a,true)),fun j => ?_⟩⟩
    exact ⟨⟨(hg (a,false)).1,(hg (a,false)).2 j⟩,
      ⟨(hg (a,true)).1,(hg (a,true)).2 j⟩,hl (a,false) (a,true)⟩
  obtain ⟨u,hu⟩ := helly_groups_space K hc hk he
  refine ⟨u,fun r hr s hs => ?_⟩
  let p : I := (⟨r,hr⟩,⟨s,hs⟩)
  obtain ⟨b,hb⟩ := hu p
  let y₀ : ↥(closedBall x r) := ⟨x,mem_closedBall_self hr.1.le⟩
  let z₀ : ↥(closedBall x s) := ⟨x,mem_closedBall_self hs.1.le⟩
  have h₀ := hb (y₀,z₀)
  exact ⟨b.1,⟨h₀.1.1,fun y hy => (hb (⟨y,hy⟩,z₀)).1.2⟩,b.2,
    ⟨h₀.2.1.1,fun z hz => (hb (y₀,⟨z,hz⟩)).2.1.2⟩,h₀.2.2⟩

end UniqueCFT.Rigidity.Velocity.Ball
end
