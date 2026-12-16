module

public import UniqueCFT.Observation.SignalSubgaussian
import Mathlib.Tactic.Ring

/-! A finite centered-block estimate. The centering condition is stated
against arbitrary tests of the other blocks, as supplied by the spatial
Markov property. No independence between the different colors is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

variable {Ω ι : Type*} [Fintype Ω]

/-- Each block is centered after testing against the other blocks. -/
def BlockCentered (p : Ω → ℝ) (X : ι → Ω → ℝ) : Prop :=
  ∀ i (G : Ω → ℝ),
    (∀ ω τ, (∀ j, j ≠ i → X j ω = X j τ) → G ω = G τ) →
    ∑ ω, p ω * G ω * X i ω = 0

variable {p : Ω → ℝ} {X : ι → Ω → ℝ}

theorem BlockCentered.exp_sum_le (h : BlockCentered p X)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (r : ι → ℝ) (hb : ∀ i ω, |X i ω| ≤ r i)
    (t : ℝ) (s : Finset ι) :
    (∑ ω, p ω * Real.exp (t * ∑ i ∈ s, X i ω)) ≤
      Real.exp ((∑ i ∈ s, r i ^ 2) * t ^ 2 / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | @insert i s hi ih =>
    let G := fun ω => Real.exp (t * ∑ j ∈ s, X j ω)
    have hc : ∑ ω, p ω * G ω * X i ω = 0 := by
      refine h i G fun ω τ hω => ?_
      unfold G
      rw [Finset.sum_congr rfl (fun j hj => hω j (by rintro rfl; exact hi hj))]
    have hW (ω : Ω) : 0 ≤ p ω * G ω := mul_nonneg (hp ω) (Real.exp_pos _).le
    have hstep := weighted_exp_le_of_centered (fun ω => p ω * G ω) (X i) (r i)
      hW (hb i) hc t
    simp only [Finset.sum_insert hi]
    calc
      _ = ∑ ω, p ω * G ω * Real.exp (t * X i ω) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        unfold G
        rw [mul_add, Real.exp_add]
        ring
      _ ≤ _ := hstep
      _ ≤ Real.exp ((∑ j ∈ s, r j ^ 2) * t ^ 2 / 2) * Real.exp (r i ^ 2 * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem BlockCentered.subgaussian [Fintype ι] (h : BlockCentered p X)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (r : ι → ℝ) (hb : ∀ i ω, |X i ω| ≤ r i)
    {a : ℝ} (ha : 0 ≤ a) (hcost : ∑ i, r i ^ 2 ≤ a ^ 2) :
    Subgaussian p (fun ω => ∑ i, X i ω) a := by
  refine ⟨ha, fun t => (h.exp_sum_le hp h1 r hb t Finset.univ).trans (Real.exp_le_exp.mpr ?_)⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (sq_nonneg _)) zero_le_two

/-- A finite conditional expectation identity. The predictor only needs
to give the correct average against tests of the outside record. -/
def Predicts {B : Type*} (p Z H : Ω → ℝ) (R : Ω → B) : Prop :=
  ∀ G : Ω → ℝ, (∀ ω τ, R ω = R τ → G ω = G τ) →
    (∑ ω, p ω * G ω * Z ω) = ∑ ω, p ω * G ω * H ω

namespace Predicts

variable {B C : Type*} {Z H : Ω → ℝ} {R : Ω → B}

theorem refl (p Z : Ω → ℝ) (R : Ω → B) : Predicts p Z Z R :=
  fun _ _ => rfl

theorem coarsen (h : Predicts p Z H R) (T : Ω → C)
    (hT : ∀ ω τ, R ω = R τ → T ω = T τ) : Predicts p Z H T :=
  fun G hG => h G fun ω τ hω => hG ω τ (hT ω τ hω)

/-- Conditional means multiply across the two independent replicas,
even when the tested function of both exterior records does not split. -/
theorem prod {Ω' : Type*} [Fintype Ω'] {q Z' H' : Ω' → ℝ} {T : Ω' → C}
    (h : Predicts p Z H R) (h' : Predicts q Z' H' T) :
    Predicts (fun z : Ω × Ω' => p z.1 * q z.2) (fun z => Z z.1 * Z' z.2)
      (fun z => H z.1 * H' z.2) (fun z => (R z.1, T z.2)) := by
  intro G hG
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ ω, ∑ τ, p ω * q τ * G (ω, τ) * (Z ω * H' τ) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      have he := h' (fun τ => p ω * G (ω, τ) * Z ω) (fun τ τ' ht => by
        rw [hG (ω, τ) (ω, τ') (Prod.ext rfl ht)])
      simpa only [mul_assoc, mul_comm, mul_left_comm] using he
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun ω τ => p ω * q τ * G (ω, τ) * (H ω * H' τ))]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have he := h (fun ω => q τ * G (ω, τ) * H' τ) (fun ω ω' hw => by
        rw [hG (ω, τ) (ω', τ) (Prod.ext hw rfl)])
      simpa only [mul_assoc, mul_comm, mul_left_comm] using he

end Predicts

end UniqueCFT.Observation.Signal
end
