module

public import NonGaussianQFT.Current.LabelSum
public import NonGaussianQFT.Current.Pairing

/-! Removing the bias towards sites visited by both source components.
Inverse-square weights are total functions, including at zero potential. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical

variable {V E : Type}
namespace Graph

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (g : Graph V E)

def visitWeight (D S : Finset V) (f : V → ℝ) (x : V) : ℝ :=
  (g.potential D S f x ^ 2)⁻¹

theorem visitWeight_nonneg (D S : Finset V) (f : V → ℝ) (x : V) :
    0 ≤ g.visitWeight D S f x :=
  inv_nonneg.mpr (sq_nonneg _)

private theorem two_ge_zero (D : Finset V) (p q : Source V)
    (F : State E → State E → ℝ) (hF : ∀ n m, 0 ≤ F n m) : 0 ≤ g.two D p q F :=
  Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) (hF n m)

theorem totalHit_nonneg (D S : Finset V) (f : V → ℝ) (hf : ∀ a ∈ S, 0 ≤ f a) :
    0 ≤ g.totalHit D S f := by
  refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
    Finset.sum_nonneg fun c hc => Finset.sum_nonneg fun d hd => mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hf _ ha) (hf _ hb)) (hf _ hc)) (hf _ hd)) ?_
  unfold hitMass trials
  refine g.two_ge_zero _ _ _ _ fun n m => g.two_ge_zero _ _ _ _ fun r s => ?_
  dsimp only
  split <;> norm_num

theorem visitMoment_nonneg (D S : Finset V) (f : V → ℝ) :
    0 ≤ g.visitMoment D S f (g.visitWeight D S f) :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (g.visitWeight_nonneg _ _ _ _) (g.visitWeight_nonneg _ _ _ _))
      (sq_nonneg _)

/-- After summing the labels, all three choices of partner have the same law. -/
theorem le_weightedHit_of_hitAt (D S : Finset V) (f : V → ℝ) (hf : ∀ a ∈ S, 0 ≤ f a)
    (h : ∀ a b c d x : V,
      2 * (g.Z D (pair a x) * g.Z D (pair x b) * g.Z D (pair x c) * g.Z D (pair x d)) ≤
        g.hitAt D a b c d x + g.hitAt D a c b d x + g.hitAt D a d b c x) :
    2 * (∑ x ∈ S, g.potential D S f x ^ 2) ≤
      3 * g.weightedHit D S f (g.visitWeight D S f) := by
  unfold weightedHit
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  let u (a : V) := g.Z D (pair a x)
  let F (a b c d : V) := g.hitAt D a b c d x
  have hl := quartetSum_mono S f (fun a b c d => u a * u b * u c * u d * 2)
    (fun a b c d => F a b c d + F a c b d + F a d b c) hf
    (fun a _ b _ c _ d _ => by
      dsimp only [u, F]
      rw [mul_comm _ (2 : ℝ), pair_comm b x, pair_comm c x, pair_comm d x]
      exact h a b c d x)
  rw [quartetSum_mul, quartetSum_prod, quartetSum_add, quartetSum_add,
    quartetSum_swap S f F, quartetSum_cycle S f F] at hl
  have heq : g.visitWeight D S f x * (g.potential D S f x ^ 4 * 2) =
      2 * g.potential D S f x ^ 2 := by
    unfold visitWeight
    by_cases hz : g.potential D S f x = 0
    · simp [hz]
    field_simp
  rw [← heq]
  exact (mul_le_mul_of_nonneg_left hl (g.visitWeight_nonneg D S f x)).trans_eq (by
    dsimp only [F]
    ring)

/-- The fourth-cumulant identity bounds the sum of the intersection events. -/
theorem totalHit_le_of_joinedMass (D S : Finset V) (f : V → ℝ)
    (hf : ∀ a ∈ S, 0 ≤ f a)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      g.hitMass D a b c d ≤ 2 * g.joinedMass D a b c d * (g.Z D 0)^2) :
    g.totalHit D S f ≤
      (3 * bilinearSum S f (g.corr D)^2 - g.fourthMoment D S f) * (g.Z D 0)^4 := by
  apply (quartetSum_mono S f (g.hitMass D) (fun a b c d => g.deficit D a b c d * (g.Z D 0)^2)
    hf (fun a ha b hb c hc d hd => by rw [g.deficit_eq]; exact h a ha b hb c hc d hd)).trans_eq
  rw [quartetSum_mul, g.quartetSum_deficit]
  ring

private theorem sum_visits_le (D S : Finset V) (f : V → ℝ)
    (hf : ∀ a ∈ S, 0 ≤ f a) (x y : V)
    (h : ∀ a ∈ S, ∀ b ∈ S, g.visitTwo D a b x y ≤ (g.Z D 0)^2 *
      (g.corr D a x * g.corr D x y * g.corr D y b +
       g.corr D a y * g.corr D y x * g.corr D x b)) :
    bilinearSum S f (fun a b => g.visitTwo D a b x y) ≤
      2 * g.corr D x y * g.potential D S f x * g.potential D S f y := by
  let P (i j a b : V) := f a * g.Z D (pair a i) * (f b * g.Z D (pair b j))
  have hp (i j : V) : (∑ a ∈ S, ∑ b ∈ S, P i j a b) =
      g.potential D S f i * g.potential D S f j := by
    rw [potential, potential, Finset.sum_mul_sum]
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, (P x y a b + P y x a b) * g.corr D x y := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        (mul_le_mul_of_nonneg_left (h a ha b hb) (mul_nonneg (hf _ ha) (hf _ hb))).trans_eq ?_
      dsimp only [P]
      have hs (u v : V) : g.corr D u v = g.corr D v u := by unfold corr; rw [pair_comm u v]
      rw [hs y x, hs y b, hs x b, g.Z_pair_eq D a x, g.Z_pair_eq D a y,
        g.Z_pair_eq D b x, g.Z_pair_eq D b y]
      ring
    _ = _ := by
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, hp]
      ring

/-- Pair visits in one trial give the bubble sum for two independent trials. -/
theorem visitMoment_le_of_visitTwo (D S : Finset V) (f : V → ℝ) (hf : ∀ a ∈ S, 0 ≤ f a)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ S, ∀ b ∈ S,
      g.visitTwo D a b x y ≤ (g.Z D 0)^2 *
        (g.corr D a x * g.corr D x y * g.corr D y b +
         g.corr D a y * g.corr D y x * g.corr D x b)) :
    g.visitMoment D S f (g.visitWeight D S f) ≤
      4 * ∑ x ∈ S, ∑ y ∈ S, g.corr D x y ^ 2 := by
  unfold visitMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hn : 0 ≤ bilinearSum S f (fun a b => g.visitTwo D a b x y) := by
    refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
      mul_nonneg (mul_nonneg (hf _ ha) (hf _ hb)) ?_
    unfold visitTwo
    refine g.two_ge_zero _ _ _ _ fun n m => ?_
    split <;> norm_num
  have hle := g.sum_visits_le D S f hf x y (h x hx y hy)
  apply (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hn (hn.trans hle)).mpr hle)
    (mul_nonneg (g.visitWeight_nonneg D S f x) (g.visitWeight_nonneg D S f y))).trans
  unfold visitWeight
  by_cases hx0 : g.potential D S f x = 0
  · simp only [hx0, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    positivity
  by_cases hy0 : g.potential D S f y = 0
  · simp only [hy0, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  apply le_of_eq
  field_simp
  ring

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
