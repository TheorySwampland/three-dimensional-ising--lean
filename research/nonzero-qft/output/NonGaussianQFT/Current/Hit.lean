module

public import NonGaussianQFT.Current.PairingVisit
public import NonGaussianQFT.Current.HitSwitch
public import NonGaussianQFT.Current.Explore

/-! A hit with a common visit, obtained by choosing a partner among three
independent arms and switching the selected pair outside the inspected edges. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- The four currents start at a common site. The first is directed towards
the common site so that a switch with the second arm gives the original pair. -/
private def arms (D : Finset V) (a b c d x : V)
    (F : State E → State E → State E → State E → ℝ) : ℝ :=
  g.two D (pair a x) (pair x b) (fun n m =>
    g.two D (pair x c) (pair x d) (F n m))

private theorem two_exchange (D : Finset V) (p q r s : Source V)
    (F : State E → State E → State E → State E → ℝ) :
    g.two D p q (fun n m => g.two D r s (F n m)) =
    g.two D r s (fun u v => g.two D p q (fun n m => F n m u v)) := by
  let W (nm uv : State E × State E) :=
    (g.mass D p nm.1 * g.mass D q nm.2) *
      (g.mass D r uv.1 * g.mass D s uv.2 * F nm.1 nm.2 uv.1 uv.2)
  have h : (∑ nm, ∑ uv, W nm uv) = ∑ uv, ∑ nm, W nm uv := Finset.sum_comm
  simp only [Fintype.sum_prod_type] at h
  simp only [two, Finset.mul_sum]
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  exact mul_left_comm _ _ _

private theorem arms_add (D : Finset V) (a b c d x : V)
    (F G : State E → State E → State E → State E → ℝ) :
    g.arms D a b c d x (fun n m r s => F n m r s + G n m r s) =
      g.arms D a b c d x F + g.arms D a b c d x G := by
  simp only [arms, two, mul_add, Finset.sum_add_distrib]

private theorem arms_two (D : Finset V) (a b c d x : V) :
    g.arms D a b c d x (fun _ _ _ _ => 2) =
      2 * (g.Z D (pair a x) * g.Z D (pair x b) * g.Z D (pair x c) * g.Z D (pair x d)) := by
  have hc (p q : Source V) (z : ℝ) :
      g.two D p q (fun _ _ => z) = g.Z D p * g.Z D q * z := by
    simp only [two, Z, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [arms, hc, hc]
  ring

private theorem arms_swap_middle (D : Finset V) (a b c d x : V)
    (F : State E → State E → State E → State E → ℝ) :
    g.arms D a b c d x (fun n m r s => F n r m s) = g.arms D a c b d x F := by
  simp only [arms, two, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem arms_swap_last (D : Finset V) (a b c d x : V)
    (F : State E → State E → State E → State E → ℝ) :
    g.arms D a b c d x (fun n m r s => F n m s r) = g.arms D a b d c x F := by
  unfold arms
  apply congrArg (g.two D _ _)
  funext n m
  unfold two
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm (g.mass D (pair x c) r)]

private theorem arms_rotate (D : Finset V) (a b c d x : V)
    (F : State E → State E → State E → State E → ℝ) :
    g.arms D a b c d x (fun n m r s => F n s m r) = g.arms D a d b c x F := by
  exact (g.arms_swap_last D a b c d x (fun n m r s => F n r m s)).trans
    (g.arms_swap_middle D a b d c x F)

/-- The first color reaches the target and the full pair visits the marked site. -/
private def redVisit (a x : V) (T : Finset V) (n m : State E) : ℝ :=
  if ¬Disjoint (g.cluster (occupied n) a) T ∧ x ∈ g.root a n m then 1 else 0

/-- The partner can be switched to the first color without changing the inspection. -/
private def eligible (a b x : V) (T : Finset V) (n m : State E) : ℝ :=
  if g.Linked ((occupied n ∪ occupied m) \ g.inspect (occupied n) a T) x b then 1 else 0

private theorem eligible_le_redVisit (D : Finset V) (a b x : V) {T : Finset V} (hx : x ∈ T) :
    g.two D (pair a x) (pair x b) (g.eligible a b x T) ≤
      g.two D (pair a b) 0 (g.redVisit a x T) := by
  let I (n : State E) := g.inspect (occupied n) a T
  let F := g.redVisit a x T
  have hs := g.two_switch_inspected D (pair a x) (pair x b) x b I F (by
    intro n m n' m' hu hn
    obtain ⟨hi, hhit⟩ := g.inspect_occupied_congr (a := a) (T := T) hn
    refine ⟨hi, ?_⟩
    exact if_congr (and_congr hhit (by simp only [root, hu])) rfl rfl)
  simp only [pair_add, pair_add_self] at hs
  refine le_trans ?_ (le_trans hs.le ?_)
  · apply g.two_mono_of_source
    intro n m hn _
    have hax := g.linked_of_source hn
    have hroot : x ∈ g.root a n m := g.mem_cluster.mpr (hax.mono Finset.subset_union_left)
    have hF : F n m = 1 := ite_eq_left ⟨g.hit_of_linked hax hx, hroot⟩
    rw [hF]
    exact le_rfl
  · apply g.two_mono_of_source
    intro n m _ _
    split
    · exact le_rfl
    · unfold redVisit
      split <;> norm_num

/-- First switch the other trial, preserving its occupied union. On the visit
event its component rooted at the first endpoint equals the one rooted at x. -/
private theorem hitAt_eq_redVisit (D : Finset V) (a b c d x : V) :
    g.hitAt D a b c d x =
    g.two D (pair x c) (pair x d) (fun r s =>
      g.two D (pair a b) 0 (g.redVisit a x (g.root x r s))) := by
  unfold hitAt trials
  rw [g.two_exchange]
  rw [← pair_comm c x]
  refine Eq.trans ?_ (g.two_visit D c d x (fun U =>
    g.two D (pair a b) 0 (g.redVisit a x (g.cluster U x))))
  apply congrArg (g.two D (pair c d) 0)
  funext r s
  by_cases hx : x ∈ g.root c r s
  · have he : g.cluster (occupied r ∪ occupied s) x = g.root c r s := g.cluster_eq_of_mem hx
    simp only [hx, and_true, ite_true, he, Hit]
    rfl
  · simp [hx, two]

/-- Eligibility in four independent arms is a lower bound on the hit with a
common visit in the original two trials. -/
private def eligibleArm (a b x : V) (n m r s : State E) : ℝ :=
  g.eligible a b x (g.root x r s) n m

private theorem eligibleArm_le_hitAt (D : Finset V) (a b c d x : V) :
    g.arms D a b c d x (g.eligibleArm a b x) ≤ g.hitAt D a b c d x := by
  rw [arms, g.two_exchange, g.hitAt_eq_redVisit]
  apply g.two_mono_of_source
  intro r s _ _
  exact g.eligible_le_redVisit D a b x (g.mem_cluster_self (occupied r ∪ occupied s) x)

/-- The event in which both trials visit x and the first color hits the other
complete component captures at least two of the three pairings in aggregate. -/
theorem le_hitAt (D : Finset V) (a b c d x : V) :
    2 * (g.Z D (pair a x) * g.Z D (pair x b) * g.Z D (pair x c) * g.Z D (pair x d)) ≤
      g.hitAt D a b c d x + g.hitAt D a c b d x + g.hitAt D a d b c x := by
  let partnerB := g.eligibleArm a b x
  let partnerC := fun n m r s => g.eligibleArm a c x n r m s
  let partnerD := fun n m r s => g.eligibleArm a d x n s m r
  calc
    _ = g.arms D a b c d x (fun _ _ _ _ => 2) := (g.arms_two D a b c d x).symm
    _ ≤ g.arms D a b c d x
        (fun n m r s => partnerB n m r s + partnerC n m r s + partnerD n m r s) := by
      apply g.two_mono_of_source
      intro n m _ hm
      apply g.two_mono_of_source
      intro r s hr hs
      exact g.two_le_inspect_eligible (U := occupied n) a (g.linked_of_source hm)
        (g.linked_of_source hr) (g.linked_of_source hs)
    _ = g.arms D a b c d x partnerB + g.arms D a c b d x (g.eligibleArm a c x) +
        g.arms D a d b c x (g.eligibleArm a d x) := by
      rw [g.arms_add D a b c d x (fun n m r s => partnerB n m r s + partnerC n m r s) partnerD,
        g.arms_add D a b c d x partnerB partnerC]
      exact congrArg₂ (· + ·)
        (congrArg (_ + ·) (g.arms_swap_middle D a b c d x (g.eligibleArm a c x)))
        (g.arms_rotate D a b c d x (g.eligibleArm a d x))
    _ ≤ _ := add_le_add
      (add_le_add (g.eligibleArm_le_hitAt D a b c d x) (g.eligibleArm_le_hitAt D a c b d x))
      (g.eligibleArm_le_hitAt D a d b c x)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
