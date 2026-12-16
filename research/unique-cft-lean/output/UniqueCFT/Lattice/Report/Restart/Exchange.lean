module

public import UniqueCFT.Lattice.Report.Restart.Secant
public import UniqueCFT.Lattice.Report.Response.Block.Noise
import Mathlib.Tactic.Linarith

/-! One-coordinate comparison of finite product laws. Only the
independent private reports are exchanged. The hidden spin state
is kept fixed throughout the calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open Response Response.Block

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

theorem refresh (p : I → Law A) (i : I) (f : (I → A) → ℝ) :
    (Law.array p).mean f =
      (Law.array p).mean (fun x => (p i).mean (fun a => f (Function.update x i a))) := by
  have he (x y : I → A) : splice {i} y x = Function.update x i (y i) := by
    funext j
    by_cases hj : j = i <;> simp [splice,hj]
  rw [← Law.pair_left (Law.array p) (Law.array p) f,
    Law.swap_mean (S := {i}) (p := p) (q := p) (fun _ _ => rfl),Law.pair_mean]
  apply congrArg (Law.array p).mean
  funext x
  simp only [swap,Equiv.coe_fn_mk,he]
  exact coordinate_mean p (fun a => f (Function.update x i a)) i

theorem exchange_one (p q : I → Law A) (i : I) (f g : (I → A) → ℝ) {C : ℝ}
    (hp : ∀ j, j ≠ i → p j = q j)
    (h : ∀ x, |(p i).mean (fun a => f (Function.update x i a)) -
      (q i).mean (fun a => g (Function.update x i a))| ≤ C) :
    |(Law.array p).mean f - (Law.array q).mean g| ≤ C := by
  have hl : Reads (Finset.univ.erase i) (fun x => (q i).mean
      (fun a => g (Function.update x i a))) := by
    intro x y hxy
    apply congrArg (q i).mean
    funext a
    apply congrArg g
    funext j
    by_cases hj : j = i
    · simp [hj]
    rw [Function.update_of_ne hj,Function.update_of_ne hj,hxy j
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)]
  rw [refresh p i f,refresh q i g,← Law.array_local hl
    (fun j hj => hp j (Finset.mem_erase.mp hj).1),← Law.mean_sub]
  exact (Law.array p).abs_mean_bound h

theorem exchange (p q : I → Law A) (f : Finset I → (I → A) → ℝ) (C : I → ℝ)
    (h : ∀ S : Finset I, ∀ i ∉ S, ∀ x,
      |(p i).mean (fun a => f (insert i S) (Function.update x i a)) -
        (q i).mean (fun a => f S (Function.update x i a))| ≤ C i) :
    |(Law.array p).mean (f Finset.univ) - (Law.array q).mean (f ∅)| ≤ ∑ i, C i := by
  let P (S : Finset I) := fun j => if j ∈ S then p j else q j
  suffices ∀ S : Finset I,
      |(Law.array (P S)).mean (f S) - (Law.array q).mean (f ∅)| ≤ ∑ i ∈ S, C i by
    simpa only [P,Finset.mem_univ,ite_true] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [P]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    apply (abs_sub_le _ ((Law.array (P S)).mean (f S)) _).trans
    refine add_le_add (exchange_one _ _ i _ _ ?_ ?_) ih
    · intro j hj
      simp [P,hj]
    intro x
    simpa only [P,Finset.mem_insert_self,ite_true,ite_eq_right hi] using h S i hi x

def centered (p : I → Law A) (H : A → ℝ) (w : I → ℝ) (z : ℝ) :=
  (Law.array p).mean (fun x => profile (z + ∑ i, noise p w H i x))

theorem centered_change (p q : I → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (w : I → ℝ) (z : ℝ) :
    |centered p H w z - centered q H w z| ≤
      ∑ i, 12 * (w i)^2 * |(p i).mean H - (q i).mean H| := by
  let P (S : Finset I) := fun j => if j ∈ S then p j else q j
  let f (S : Finset I) (x : I → A) := profile (z + ∑ j, noise (P S) w H j x)
  have h₁ : f Finset.univ = fun x => profile (z + ∑ j, noise p w H j x) := by simp [f,P]
  have h₂ : f ∅ = fun x => profile (z + ∑ j, noise q w H j x) := by simp [f,P]
  unfold centered
  rw [← h₁,← h₂]
  apply exchange
  intro S i hi x
  let u := z + ∑ j ∈ Finset.univ.erase i, noise (P S) w H j x
  have he (T : Finset I) (ht : ∀ j, j ≠ i → P T j = P S j) (a : A) :
      f T (Function.update x i a) = profile (u + w i * (H a - (P T i).mean H)) := by
    unfold f u
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),← add_assoc]
    have hg : ∑ j ∈ Finset.univ.erase i, noise (P T) w H j (Function.update x i a) =
        ∑ j ∈ Finset.univ.erase i, noise (P S) w H j x := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn := (Finset.mem_erase.mp hj).1
      rw [noise,noise,Function.update_of_ne hn,ht j hn]
    rw [hg,noise,Function.update_self]
  have hin (j : I) (hj : j ≠ i) : P (insert i S) j = P S j := by simp [P,hj]
  simp only [he _ hin,he S (fun _ _ => rfl),show P (insert i S) i = p i by simp [P],
    show P S i = q i by simp [P,hi]]
  exact center_change (p i) (q i) hH u (w i)

end UniqueCFT.Report.Restart
end
