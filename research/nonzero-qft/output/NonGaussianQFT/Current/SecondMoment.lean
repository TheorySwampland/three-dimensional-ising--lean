module

public import NonGaussianQFT.Current.Weighted

/-! A second-moment estimate for intersections of two independently sampled
current trials with weighted source labels. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Cauchy–Schwarz for a nonnegative linear functional, including zero total mass. -/
private theorem functional_cauchy_schwarz {ι : Type} (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ F, (∀ u, 0 ≤ F u) → 0 ≤ L F) (F G : ι → ℝ) :
    L (F * G) ^ 2 ≤ L (F * F) * L (G * G) := by
  have hquad (t : ℝ) : 0 ≤ L (F * F) * (t * t) + (2 * L (F * G)) * t + L (G * G) := by
    have hp : 0 ≤ L ((t * t) • (F * F) + (2 * t) • (F * G) + G * G) := by
      apply hL
      intro u
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      nlinarith only [sq_nonneg (t * F u + G u)]
    simp only [map_add, map_smul, smul_eq_mul] at hp
    linarith only [hp]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith only [hd]

private abbrev Sample (V E : Type) :=
  V × V × V × V × State E × State E × State E × State E

variable (g : Graph V E)

/-- A linear functional on observables of the four labels and four currents. -/
private def trialSum (D S : Finset V) (f : V → ℝ) : (Sample V E → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
    (f a * f b * f c * f d) •
      ∑ n : State E, ∑ m : State E,
        (g.mass D (pair a b) n * g.mass D 0 m) •
          ∑ r : State E, ∑ s : State E,
            (g.mass D (pair c d) r * g.mass D 0 s) • LinearMap.proj (a, b, c, d, n, m, r, s)

private theorem trialSum_apply (D S : Finset V) (f : V → ℝ) (F : Sample V E → ℝ) :
    g.trialSum D S f F = quartetSum S f fun a b c d =>
      g.trials D a b c d (fun n m r s => F (a, b, c, d, n, m, r, s)) := by
  simp only [trialSum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, quartetSum, trials, two]

private theorem trialSum_nonneg (D S : Finset V) (f : V → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (F : Sample V E → ℝ) (hF : ∀ u, 0 ≤ F u) :
    0 ≤ g.trialSum D S f F := by
  rw [trialSum_apply]
  apply Finset.sum_nonneg
  intro a ha
  refine Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun c hc => Finset.sum_nonneg fun d hd => ?_
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf a ha) (hf b hb)) (hf c hc))
    (hf d hd)) ?_
  refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
  refine mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
  exact mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) (hF _)

/-- The hit is tested using just the first color on the first side. -/
private def hitIndicator : Sample V E → ℝ
  | (a, _, c, _, n, _, r, s) => if g.Hit a c n r s then 1 else 0

/-- For visits the complete component is used on both sides. -/
private def visitIndicator (x : V) : Sample V E → ℝ
  | (a, _, c, _, n, m, r, s) =>
    if x ∈ g.root a n m ∧ x ∈ g.root c r s then 1 else 0

private def visitCount (S : Finset V) (w : V → ℝ) : Sample V E → ℝ :=
  ∑ x ∈ S, w x • g.visitIndicator x

private theorem indicator_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0 : ℝ) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases h : P <;> simp [h]

private theorem trialSum_hit_sq (D S : Finset V) (f : V → ℝ) :
    g.trialSum D S f (g.hitIndicator * g.hitIndicator) = g.totalHit D S f := by
  rw [trialSum_apply]
  simp only [Pi.mul_apply, hitIndicator, indicator_mul, and_self]
  rfl

private theorem trialSum_hit_visit (D S : Finset V) (f : V → ℝ) (x : V) :
    g.trialSum D S f (g.hitIndicator * g.visitIndicator x) =
      quartetSum S f (fun a b c d => g.hitAt D a b c d x) := by
  rw [trialSum_apply]
  simp only [Pi.mul_apply, hitIndicator, visitIndicator, indicator_mul, hitAt]

private theorem trialSum_hit_count (D S : Finset V) (f w : V → ℝ) :
    g.trialSum D S f (g.hitIndicator * g.visitCount S w) = g.weightedHit D S f w := by
  simp only [visitCount, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
    trialSum_hit_visit, weightedHit]

/-- Independent current pairs give a product for observables that separate
the two trials. No partition functions have to be divided out. -/
private theorem trials_product (D : Finset V) (a b c d : V)
    (F G : State E → State E → ℝ) :
    g.trials D a b c d (fun n m r s => F n m * G r s) =
      g.two D (pair a b) 0 F * g.two D (pair c d) 0 G := by
  simp only [trials, two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

omit [Fintype V] [DecidableEq V] in
private theorem quartet_product (S : Finset V) (f : V → ℝ) (F G : V → V → ℝ) :
    quartetSum S f (fun a b c d => F a b * G c d) =
      bilinearSum S f F * bilinearSum S f G := by
  simp only [quartetSum, bilinearSum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem visitIndicator_product (a b c d x y : V) (n m r s : State E) :
    g.visitIndicator x (a, b, c, d, n, m, r, s) * g.visitIndicator y (a, b, c, d, n, m, r, s) =
      (if x ∈ g.root a n m ∧ y ∈ g.root a n m then 1 else 0) *
        (if x ∈ g.root c r s ∧ y ∈ g.root c r s then 1 else 0) := by
  simp only [visitIndicator, indicator_mul]
  exact if_congr (by tauto) rfl rfl

private theorem trialSum_visit_product (D S : Finset V) (f : V → ℝ) (x y : V) :
    g.trialSum D S f (g.visitIndicator x * g.visitIndicator y) =
      bilinearSum S f (fun a b => g.visitTwo D a b x y) ^ 2 := by
  rw [trialSum_apply, sq, ← quartet_product]
  simp only [Pi.mul_apply, visitIndicator_product, trials_product, visitTwo]

private theorem trialSum_count_sq (D S : Finset V) (f w : V → ℝ) :
    g.trialSum D S f (g.visitCount S w * g.visitCount S w) = g.visitMoment D S f w := by
  simp only [visitCount, Finset.sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, trialSum_visit_product, visitMoment]

/-- Cauchy–Schwarz for the hit indicator and the signed weighted number of
common visits. The nonnegative source weights may vanish on any labels. -/
theorem weightedHit_sq_le (D S : Finset V) (f w : V → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    g.weightedHit D S f w ^ 2 ≤ g.totalHit D S f * g.visitMoment D S f w := by
  simpa only [trialSum_hit_count, trialSum_hit_sq, trialSum_count_sq] using
    functional_cauchy_schwarz (g.trialSum D S f) (g.trialSum_nonneg D S f hf)
      g.hitIndicator (g.visitCount S w)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
