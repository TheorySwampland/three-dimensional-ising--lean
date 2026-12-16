module

public import UniqueCFT.Observation.Collision.Branch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accounting for removed and retained labels

Each branch specifies the square root of its removed volume, the bound
on the observable after conditioning, and the number and width of nearby
positions that are still integrated by the replica estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

variable {N n m : ℕ}

namespace Branch

/-- Number of positions fixed before conditioning. -/
def removed : Branch N → ℕ
  | single | crowdedSingle _ => 1
  | cancellation _ | pair _ | crowdedPair _ _ => 2
  | triple _ _ | crowdedTriple _ _ _ => 3

/-- Number of remaining positions required to lie in smaller boxes. -/
def nearby : Branch N → ℕ
  | crowdedSingle _ => 3
  | crowdedPair _ _ => 2
  | crowdedTriple _ _ _ => 1
  | _ => 0

theorem removed_pos (b : Branch N) : 0 < b.removed := by cases b <;> simp [removed]

theorem removed_add_nearby (b : Branch N) : b.removed + b.nearby = b.arity := by
  cases b <;> rfl

end Branch

namespace Regime

variable (s : Regime)

/-- Square root of the volume cost, up to the fixed geometric constant. -/
def volumeFactor : Branch N → ℝ
  | .single | .crowdedSingle _ => s.l ^ (3 / 2 : ℝ)
  | .cancellation i | .pair i | .crowdedPair i _ =>
      s.l ^ (3 / 2 : ℝ) * s.width i ^ (3 / 2 : ℝ)
  | .triple i j | .crowdedTriple i j _ =>
      s.l ^ (3 / 2 : ℝ) * s.width i ^ (3 / 2 : ℝ) * s.width j ^ (3 / 2 : ℝ)

/-- Size of the conditioned observable without fixed constants or velocity. -/
def amplitude : Branch N → ℝ
  | .single => s.l ^ (-1 - s.γ)
  | .cancellation i => s.width i ^ (-2 * s.γ)
  | .pair i => s.width i ^ (-1 : ℝ) * s.l ^ (-2 * s.γ)
  | .crowdedPair i j => s.width i ^ (-1 : ℝ) * s.width j ^ (-2 * s.γ)
  | .crowdedSingle i => s.width i ^ (-1 - s.γ)
  | .triple i j => s.width i ^ (-1 : ℝ) * s.width j ^ (-2 * s.γ) * s.l ^ (-s.γ)
  | .crowdedTriple i j k =>
      s.width i ^ (-1 : ℝ) * s.width j ^ (-2 * s.γ) * s.width k ^ (-s.γ)

/-- Width of the smaller boxes used for the additional positions. -/
def nearWidth : Branch N → ℝ
  | .crowdedPair _ j => s.width j
  | .crowdedSingle i => s.width i
  | .crowdedTriple _ _ k => s.width k
  | _ => s.l

theorem nearWidth_pos (b : Branch N) : 0 < s.nearWidth b := by
  cases b <;> first | exact s.pos | exact s.width_pos _

theorem amplitude_pos (b : Branch N) : 0 < s.amplitude b := by
  cases b <;> simp only [amplitude] <;>
    repeat' first | apply mul_pos | exact Real.rpow_pos_of_pos s.pos _ |
      exact Real.rpow_pos_of_pos (s.width_pos _) _

theorem volumeFactor_pos (b : Branch N) : 0 < s.volumeFactor b := by
  cases b <;> simp only [volumeFactor] <;>
    repeat' first | apply mul_pos | exact Real.rpow_pos_of_pos s.pos _ |
      exact Real.rpow_pos_of_pos (s.width_pos _) _

theorem localCost_eq (b : Branch N) :
    s.localCost b = s.volumeFactor b * s.amplitude b *
      (s.nearWidth b ^ kappa s.γ) ^ b.nearby := by
  cases b <;>
    simp only [localCost, volumeFactor, amplitude, nearWidth, Branch.nearby, single,
      pair, cancellation, crowdedPair, crowdedSingle, triple, crowdedTriple] <;> ring

/-- `I` indexes exactly those remaining coordinates with a smaller window. -/
def boxWidth (b : Branch N) (I : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ I then s.nearWidth b else s.l

theorem boxWidth_pos (b : Branch N) (I : Finset (Fin m)) (i : Fin m) :
    0 < s.boxWidth b I i := by
  unfold boxWidth
  split
  · exact s.nearWidth_pos b
  · exact s.pos

theorem prod_boxWidth (b : Branch N) {I : Finset (Fin m)} (hI : I.card = b.nearby) :
    (∏ i, s.boxWidth b I i ^ kappa s.γ) =
      (s.nearWidth b ^ kappa s.γ) ^ b.nearby * s.residual (m - b.nearby) := by
  have h (i : Fin m) : s.boxWidth b I i ^ kappa s.γ =
      if i ∈ I then s.nearWidth b ^ kappa s.γ else s.l ^ kappa s.γ := by
    unfold boxWidth
    split <;> rfl
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h₁ : Finset.univ.filter (fun i => i ∈ I) = I := by ext; simp
  have h₂ : Finset.univ.filter (fun i => i ∉ I) = Iᶜ := by ext; simp
  rw [h₁, h₂, Finset.card_compl, Fintype.card_fin, hI, residual, Real.rpow_mul_natCast s.pos.le]

theorem cost_eq (b : Branch N) (hn : b.removed + m = n)
    {I : Finset (Fin m)} (hI : I.card = b.nearby) :
    s.cost n b = s.volumeFactor b * s.amplitude b *
      ∏ i, s.boxWidth b I i ^ kappa s.γ := by
  have hle : b.nearby ≤ m := by
    rw [← hI]
    simpa using I.card_le_univ
  have hsum := b.removed_add_nearby
  rw [cost, ite_eq_left (show b.arity ≤ n by omega), localCost_eq,
    s.prod_boxWidth b hI, show n - b.arity = m - b.nearby by omega, mul_assoc]

theorem cost_nonneg (n : ℕ) (b : Branch N) : 0 ≤ s.cost n b := by
  have hx := s.volumeFactor_pos b
  have hy := s.amplitude_pos b
  have hz := s.nearWidth_pos b
  have hr := s.residual_pos (n - b.arity)
  unfold cost
  split
  · rw [localCost_eq]
    positivity
  · exact le_rfl

end Regime
end UniqueCFT.Observation.Collision
end
