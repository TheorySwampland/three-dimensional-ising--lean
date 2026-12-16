module

public import NonGaussianQFT.Current.Trial

/-! Cauchy–Schwarz on the three pairings of four fixed vertices. A sample
retains the two roots used by the hit and visit events. Each pairing is
counted with multiplicity, even if some vertices coincide. -/

@[expose] public section
noncomputable section
namespace IsingI.FourPoint

open Classical ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type}

/-- The three labelled products, with a common first label. -/
def pairing (K : V → V → ℝ) (a b c d : V) : ℝ :=
  K a b * K c d + K a c * K b d + K a d * K b c

/-- The positive functional may have mass zero. -/
private theorem cauchy {ι : Type} (L : (ι → ℝ) →ₗ[ℝ] ℝ)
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

private abbrev Sample (V E : Type) := V × V × State E × State E × State E × State E

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (g : Graph V E)

private def trial (D : Finset V) (a b c d : V) : (Sample V E → ℝ) →ₗ[ℝ] ℝ :=
  ∑ n : State E, ∑ m : State E,
    (g.mass D (pair a b) n * g.mass D 0 m) •
      ∑ r : State E, ∑ s : State E,
        (g.mass D (pair c d) r * g.mass D 0 s) • LinearMap.proj (a, c, n, m, r, s)

private theorem trial_apply (D : Finset V) (a b c d : V) (F : Sample V E → ℝ) :
    trial g D a b c d F =
      g.trials D a b c d (fun n m r s => F (a, c, n, m, r, s)) := by
  simp only [trial, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, Graph.trials, Graph.two]

private theorem trial_nonneg (D : Finset V) (a b c d : V)
    (F : Sample V E → ℝ) (hF : ∀ u, 0 ≤ F u) :
    0 ≤ trial g D a b c d F := by
  rw [trial_apply]
  refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
  refine mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
  exact mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) (hF _)

private def hit : Sample V E → ℝ
  | (a, c, n, _, r, s) => if g.Hit a c n r s then 1 else 0

private def visit (x : V) : Sample V E → ℝ
  | (a, c, n, m, r, s) => if x ∈ g.root a n m ∧ x ∈ g.root c r s then 1 else 0

private def count (S : Finset V) (w : V → ℝ) : Sample V E → ℝ :=
  ∑ x ∈ S, w x • visit g x

private theorem indicator_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0 : ℝ) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases h : P <;> simp [h]

private theorem trial_hit_sq (D : Finset V) (a b c d : V) :
    trial g D a b c d (hit g * hit g) = g.hitMass D a b c d := by
  rw [trial_apply]
  simp only [Pi.mul_apply, hit, indicator_mul, and_self]
  rfl

private theorem trial_hit_visit (D : Finset V) (a b c d x : V) :
    trial g D a b c d (hit g * visit g x) = g.hitAt D a b c d x := by
  rw [trial_apply]
  simp only [Pi.mul_apply, hit, visit, indicator_mul, Graph.hitAt]

/-- Independent trials factor for products of separate observables. -/
private theorem trials_product (D : Finset V) (a b c d : V)
    (F G : State E → State E → ℝ) :
    g.trials D a b c d (fun n m r s => F n m * G r s) =
      g.two D (pair a b) 0 F * g.two D (pair c d) 0 G := by
  simp only [Graph.trials, Graph.two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

private theorem visit_product (a c x y : V) (n m r s : State E) :
    visit g x (a, c, n, m, r, s) * visit g y (a, c, n, m, r, s) =
      (if x ∈ g.root a n m ∧ y ∈ g.root a n m then 1 else 0) *
        (if x ∈ g.root c r s ∧ y ∈ g.root c r s then 1 else 0) := by
  simp only [visit, indicator_mul]
  exact if_congr (by tauto) rfl rfl

private theorem trial_visit_product (D : Finset V) (a b c d x y : V) :
    trial g D a b c d (visit g x * visit g y) =
      g.visitTwo D a b x y * g.visitTwo D c d x y := by
  rw [trial_apply]
  simp only [Pi.mul_apply, visit_product, trials_product, Graph.visitTwo]

/-- Equation (3), Cauchy–Schwarz before using either bound on the hits.
The weights may have either sign at this step. -/
theorem three_trials_cs (D S : Finset V) (w : V → ℝ) (a b c d : V) :
    (∑ x ∈ S, w x *
      (g.hitAt D a b c d x + g.hitAt D a c b d x + g.hitAt D a d b c x)) ^ 2 ≤
    (g.hitMass D a b c d + g.hitMass D a c b d + g.hitMass D a d b c) *
      (∑ x ∈ S, ∑ y ∈ S, (w x * w y) *
        pairing (fun i j => g.visitTwo D i j x y) a b c d) := by
  let T := trial g D a b c d + trial g D a c b d + trial g D a d b c
  have hT (F : Sample V E → ℝ) (hF : ∀ u, 0 ≤ F u) : 0 ≤ T F :=
    add_nonneg (add_nonneg (trial_nonneg g D a b c d F hF)
      (trial_nonneg g D a c b d F hF)) (trial_nonneg g D a d b c F hF)
  have h := cauchy T hT (hit g) (count g S w)
  simp only [count, Finset.sum_mul_sum, smul_mul_smul_comm] at h
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul] at h
  simpa only [T, LinearMap.add_apply, trial_hit_sq, trial_hit_visit,
    trial_visit_product, pairing, Finset.mul_sum] using h

end IsingI.FourPoint
end
