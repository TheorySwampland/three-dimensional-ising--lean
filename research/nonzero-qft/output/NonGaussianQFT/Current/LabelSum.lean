module

public import NonGaussianQFT.Current.Weighted
public import NonGaussianQFT.Current.Connectivity

/-! Exchangeability of four source labels, and conversion of unnormalized
source partition functions to spin moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical

variable {V E : Type}

section
variable (S : Finset V) (f : V → ℝ) (F H : V → V → V → V → ℝ)

theorem quartetSum_mono (hf : ∀ a ∈ S, 0 ≤ f a)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, F a b c d ≤ H a b c d) :
    quartetSum S f F ≤ quartetSum S f H := by
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left (h a ha b hb c hc d hd) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hf _ ha) (hf _ hb)) (hf _ hc)) (hf _ hd)

theorem quartetSum_add :
    quartetSum S f (fun a b c d => F a b c d + H a b c d) =
      quartetSum S f F + quartetSum S f H := by
  simp only [quartetSum, mul_add, Finset.sum_add_distrib]

theorem quartetSum_sub :
    quartetSum S f (fun a b c d => F a b c d - H a b c d) =
      quartetSum S f F - quartetSum S f H := by
  simp only [quartetSum, mul_sub, Finset.sum_sub_distrib]

theorem quartetSum_mul (t : ℝ) :
    quartetSum S f (fun a b c d => F a b c d * t) = quartetSum S f F * t := by
  simp only [quartetSum, Finset.sum_mul, mul_assoc]

theorem quartetSum_swap :
    quartetSum S f (fun a b c d => F a c b d) = quartetSum S f F := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  ring

theorem quartetSum_cycle :
    quartetSum S f (fun a b c d => F a d b c) = quartetSum S f F := by
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  ring

theorem quartetSum_pair (U : V → V → ℝ) :
    quartetSum S f (fun a b c d => U a b * U c d) = bilinearSum S f U ^ 2 := by
  unfold quartetSum bilinearSum
  rw [sq]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem quartetSum_prod (u : V → ℝ) :
    quartetSum S f (fun a b c d => u a * u b * u c * u d) = (∑ a ∈ S, f a * u a)^4 := by
  have hp : bilinearSum S f (fun a b => u a * u b) = (∑ a ∈ S, f a * u a)^2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [mul_assoc]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ← hp, ← quartetSum_pair]
  simp only [mul_assoc]

end

namespace Graph

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (g : Graph V E)

/-- The spin fourth moment before taking the cumulant. -/
def fourthMoment (D S : Finset V) (f : V → ℝ) : ℝ :=
  quartetSum S f fun a b c d => g.Z D (pair a b + pair c d) / g.Z D 0

theorem Z_pair_eq (D : Finset V) (a b : V) :
    g.Z D (pair a b) = g.corr D a b * g.Z D 0 :=
  (div_mul_cancel₀ _ (g.Z_pos D).ne').symm

theorem quartetSum_deficit (D S : Finset V) (f : V → ℝ) :
    quartetSum S f (g.deficit D) =
      (3 * bilinearSum S f (g.corr D)^2 - g.fourthMoment D S f) * (g.Z D 0)^2 := by
  let F (a b c d : V) := g.corr D a b * g.corr D c d
  let H (a b c d : V) := g.Z D (pair a b + pair c d) / g.Z D 0
  have heq : g.deficit D = fun a b c d =>
      (F a b c d + F a c b d + F a d b c - H a b c d) * (g.Z D 0)^2 := by
    funext a b c d
    dsimp only [deficit, F, H]
    rw [g.Z_pair_eq D a b, g.Z_pair_eq D c d, g.Z_pair_eq D a c,
      g.Z_pair_eq D b d, g.Z_pair_eq D a d, g.Z_pair_eq D b c]
    have hz := g.Z_pos D
    field_simp
  rw [heq, quartetSum_mul, quartetSum_sub, quartetSum_add, quartetSum_add,
    quartetSum_swap S f F, quartetSum_cycle S f F, show quartetSum S f F = _ from
      quartetSum_pair S f (g.corr D)]
  change (_ - g.fourthMoment D S f) * _ = _
  ring

theorem bilinearSum_sq_le (D S : Finset V) (f : V → ℝ) :
    (bilinearSum S f (g.corr D) * g.Z D 0)^2 ≤
      (∑ a ∈ S, f a ^ 2) * ∑ x ∈ S, g.potential D S f x ^ 2 := by
  have heq : bilinearSum S f (g.corr D) * g.Z D 0 = ∑ a ∈ S, f a * g.potential D S f a := by
    simp only [bilinearSum, potential, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pair_comm b a, g.Z_pair_eq D a b]
    ring
  rw [heq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
