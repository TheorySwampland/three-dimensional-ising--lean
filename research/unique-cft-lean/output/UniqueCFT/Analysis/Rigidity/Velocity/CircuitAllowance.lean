module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTurn
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitShortest
import Mathlib.Tactic.Ring

/-! A packet may change its reference speed at each occupied site.
Only the residual first moment is charged for a change. The reference
chord can have length zero if there is no incident positive chord. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {w α : Fin (n+1) → ℝ} {K : ℝ}

def Allowance (p : ℕ → E) (J : Fin (n+1) → E) (w α : Fin (n+1) → ℝ) (K : ℝ) : Prop :=
  let G := gaps (sites Fin.val w)
  ∃ (f : ℕ → ℕ × ℕ) (A : ℕ × ℕ → ℝ), Shortest p G f ∧ (∀ q ∈ G, 0 ≤ A q) ∧
    (∑ q ∈ G, ‖chord p q‖ * A q) ≤ K * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w ∧
    ∀ q ∈ G, 0 < ‖chord p q‖ → ∀ i, i = q.1 ∨ i = q.2 →
      |residual p Fin.val J w α i| ≤ ‖chord p (f i)‖ * A q

theorem Allowance.of_flow (hJ : net J w = 0) (hK : 0 ≤ K)
    {f : ℕ → ℕ × ℕ} (hf : Shortest p (gaps (sites Fin.val w)) f)
    (ha : ∀ q ∈ gaps (sites Fin.val w), 0 < ‖chord p q‖ → ∀ i, i = q.1 ∨ i = q.2 →
      |residual p Fin.val J w α i| ≤ ‖chord p (f i)‖ * (K * ‖flow Fin.val J w q.1‖)) :
    Allowance p J w α K := by
  refine ⟨f,fun q => K * ‖flow Fin.val J w q.1‖,hf,
    fun q _ => mul_nonneg hK (norm_nonneg _),?_,ha⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gap_cost hJ p) hK)
  rw [mul_sum]
  exact sum_le_sum fun _ _ => (mul_left_comm _ _ _).le

theorem Allowance.affordable (h : Allowance p J w α K)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i)) :
    Affordable p J w (2*K) := by
  obtain ⟨f,A,hf,hA,hB,hR⟩ := h
  unfold Affordable
  intro G d W C ε hc hε r hb hr
  let g : ℕ → ℝ := fun i => if f i ∈ G then r (f i) else 1
  have hg (i) : 1 ≤ g i := by
    unfold g
    split
    · exact (hb _ ‹_›).1
    exact le_rfl
  have he (q) (hq : q ∈ G) (he : ‖chord p q‖ = 0) : g q.1 = g q.2 := by
    unfold g
    rw [hf.2 q hq he]
  have ht := reference_work (z := Fin.val) (A := fun q => ‖chord p q‖ * A q)
    hw ha hJ hm (fun q hq => (hb q hq).1) hg he hε
    (fun q hq => mul_nonneg (norm_nonneg _) (hA q hq))
  have H (q) (hq : q ∈ G) (hp : 0 < ‖chord p q‖) (i) (hi : i = q.1 ∨ i = q.2) :
      |g i-r q| * |residual p Fin.val J w α i| ≤ ε*(‖chord p q‖ * A q) := by
    obtain ⟨hf₁,hf₂,hf₃⟩ := hf.1 q hq hp i hi
    rw [show g i = r (f i) from ite_eq_left hf₁]
    exact comparable_mult (hr (f i) hf₁ q hq) hf₂ hf₃ hε (hA q hq) (hR q hq hp i hi)
  refine ⟨1,⟨le_rfl,hc⟩,?_⟩
  rw [one_mul]
  refine (ht H).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num) hε)).trans_eq ?_
  ring

end UniqueCFT.Rigidity.Velocity.Circuit
end
